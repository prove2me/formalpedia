-- Prove2me | solution 1 for Noba2021.Bridges.initialAtomDiscountShift
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:51:31.173196+00:00
-- url     : https://prove2.me/submissions/6c14d38c-7020-4f77-935f-f0e855d8b28e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_63.hex_ec.Thm_Noba2021_Bridges_initialAtomPolicyShift
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (A : ℝ≥0 → ℝ) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hAr : ∀ t, ContinuousWithinAt A (Ici t) t) (q c : ℝ) (hc : 0 ≤ c) :
    discountedIntegral q (fun t => A t + c) = discountedIntegral q A + ENNReal.ofReal c := by
  unfold Noba2021.discountedIntegral AvramDividend.BailOut.discountedIntegral
  change (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂pathMeasure (fun t => A t+c)) =
    (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂pathMeasure A) + ENNReal.ofReal c
  rw [Noba2021.Bridges.initialAtomPolicyShift A hA hA0 hAr c hc,lintegral_add_measure,
    lintegral_smul_measure,lintegral_dirac]
  simp
