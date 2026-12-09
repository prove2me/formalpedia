-- Prove2me | solution 1 for Noba2021.Bridges.discountedCashLowerUnit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:41.166504+00:00
-- url     : https://prove2.me/submissions/a7db615c-3ef9-4071-b7d0-e9f1c6132ea3

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Theorems.hex_2e.hex_26.Thm_Noba2021_Bridges_cashHorizonNegativeNull
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hm : Monotone A) (h0 : 0 ≤ A 0)
    (hr : ∀ t, ContinuousWithinAt A (Ici t) t) (q : ℝ) :
    ENNReal.ofReal (Real.exp (-max 0 q)) * ENNReal.ofReal (A 1) ≤ discountedIntegral q A := by
  obtain ⟨B,hB0,hBA,hμ⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hm h0 hr
  have hlim : Tendsto B atBot (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0:ℝ)).mono (fun t ht => (hB0 t ht).symm))
  let C := ENNReal.ofReal (Real.exp (-max 0 q))
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (-q*t))
  have hmeasure : pathMeasure A (Icc 0 1) = ENNReal.ofReal (A 1) := by
    have H := Noba2021.Bridges.cashHorizonNegativeNull A hm h0 hr 1
    have he := congrArg (fun μ : Measure ℝ => μ univ) H
    simp only [Measure.restrict_apply_univ] at he
    rw [← he,← hμ,B.measure_Iic hlim,sub_zero]
    simpa only [NNReal.coe_one] using congrArg ENNReal.ofReal (hBA 1)
  change C * ENNReal.ofReal (A 1) ≤ ∫⁻ t, f t ∂(pathMeasure A)
  calc
    _ = ∫⁻ _ in Icc (0:ℝ) 1, C ∂(pathMeasure A) := by
      rw [lintegral_const, Measure.restrict_apply_univ,hmeasure]
    _ ≤ ∫⁻ t in Icc (0:ℝ) 1, f t ∂(pathMeasure A) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have ht' : 0 ≤ t ∧ t ≤ 1 := ht
      rcases le_or_gt 0 q with h | h
      · rw [max_eq_right h]
        nlinarith [mul_nonneg h (sub_nonneg.mpr ht'.2)]
      · rw [max_eq_left h.le,neg_zero]
        exact mul_nonneg (neg_nonneg.mpr h.le) ht'.1
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
