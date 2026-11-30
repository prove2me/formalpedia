-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateTiltLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:42:31.621352+00:00
-- url     : https://prove2.me/submissions/a4ed6ae0-f535-4093-a03f-a7b05896606b

import Mathlib
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
open Kyprianou.Ch05
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (mu : Measure (ℝ × ℝ)) (a b : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-b*y)) ∂((mu.withDensity
      (fun z => ENNReal.ofReal (Real.exp (-a*z.1)))).map Prod.snd)) =
    ∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂mu := by
  rw [lintegral_map (by fun_prop) measurable_snd,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

