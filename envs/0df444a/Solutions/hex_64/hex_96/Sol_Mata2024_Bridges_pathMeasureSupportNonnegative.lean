-- Prove2me | solution 1 for Mata2024.Bridges.pathMeasureSupportNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:37:28.859288+00:00
-- url     : https://prove2.me/submissions/59926576-5ae0-45d0-9b23-2a2800b1c1e7

import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hAm : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) :
    (∀ᵐ t : ℝ ∂pathMeasure A, 0 ≤ t) ∧ SFinite (pathMeasure A) := by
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
  rw [← hEq]
  exact ⟨(measure_eq_zero_iff_ae_notMem.mp hNeg).mono (fun t ht => le_of_not_gt ht),inferInstance⟩
