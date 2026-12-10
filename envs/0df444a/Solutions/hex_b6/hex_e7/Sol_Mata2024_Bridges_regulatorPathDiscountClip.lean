-- Prove2me | solution 1 for Mata2024.Bridges.regulatorPathDiscountClip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:35:27.865519+00:00
-- url     : https://prove2.me/submissions/5bb6e7b1-51e5-47c9-95ab-b1e1d8f5f88b

import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hAm : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t, f (t.toNNReal : ℝ) ∂pathMeasure A) = ∫⁻ t, f t ∂pathMeasure A := by
  obtain ⟨B,hB0,hBA,hEq⟩ := Noba2021.Bridges.policyRegulatorStieltjes A hAm hA0 hAr
  have hBot : Tendsto B atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_lt_atBot (0:ℝ)] with x hx
    exact (hB0 x hx).symm
  have hL : Function.leftLim B 0 = 0 := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    have H : ∀ᶠ x in 𝓝[<] (0:ℝ), x ∈ Iio (0:ℝ) := self_mem_nhdsWithin
    exact H.mono (fun x hx => (hB0 x hx).symm)
  have hNeg : B.measure (Iio (0:ℝ)) = 0 := by
    rw [B.measure_Iio hBot,hL,sub_zero,ENNReal.ofReal_zero]
  have ho : ∀ᵐ t : ℝ ∂pathMeasure A, 0 ≤ t := by
    refine ae_iff.mpr ?_
    simp only [not_le]
    have hSet : {t : ℝ | t < 0} = Iio 0 := rfl
    rw [hSet]
    simpa only [hEq] using hNeg
  apply lintegral_congr_ae
  filter_upwards [ho] with t ht
  rw [Real.coe_toNNReal _ ht]
