-- Prove2me | solution 2 for ActuarialValuation.strictSurvivalEvent_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:41.649394+00:00
-- url     : https://prove2.me/submissions/a1cd1fbb-c0bb-4344-ac40-1507224a61a9

import Mathlib
import Definitions.hex_13.hex_f6.Def_actuarial_strictSurvivalEvent
open MeasureTheory
open ActuarialValuation
theorem solution {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ℝ) (hT : Measurable T) (n : ℕ)
    : MeasurableSet (strictSurvivalEvent T n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold strictSurvivalEvent; first | fun_prop | continuity | measurability | simp_all | aesop)
