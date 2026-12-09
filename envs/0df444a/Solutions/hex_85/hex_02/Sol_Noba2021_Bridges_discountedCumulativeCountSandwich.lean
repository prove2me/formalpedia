-- Prove2me | solution 1 for Noba2021.Bridges.discountedCumulativeCountSandwich
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:54:58.068338+00:00
-- url     : https://prove2.me/submissions/305c9095-0dc1-4dc0-b36c-da3b1f625e03

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_b3.hex_8b.Thm_Noba2021_Bridges_cashCumulativeLaplace
import Theorems.hex_79.hex_ee.Thm_Noba2021_Bridges_discountedCountingLaplace
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0≤A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t)
    (U V : ℕ → WithTop ℝ≥0) (q : ℝ) (hq : 0<q)
    (h : ∀ t : ℝ≥0,
      (∑' i, if V i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (A t) ∧
        ENNReal.ofReal (A t) ≤ (∑' i, if U i≤(t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0)) :
    (∑' i, ENNReal.ofReal (disc q (V i))) ≤ discountedIntegral q A ∧
      discountedIntegral q A ≤ (∑' i, ENNReal.ofReal (disc q (U i))) := by
  rw [← Noba2021.Bridges.discountedCountingLaplace V q hq,
      ← Noba2021.Bridges.discountedCountingLaplace U q hq,
      Noba2021.Bridges.cashCumulativeLaplace A hA hA0 hAr q hq]
  exact ⟨lintegral_mono (fun t => mul_le_mul_right (h t.toNNReal).1 _),
    lintegral_mono (fun t => mul_le_mul_right (h t.toNNReal).2 _)⟩
