-- Prove2me | solution 2 for ActuarialValuation.valuationSurvivalEvent_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:49.68912+00:00
-- url     : https://prove2.me/submissions/ccdf1d61-b0ea-447b-bc14-a01fd56c8a22

import Mathlib
import Definitions.hex_82.hex_85.Def_actuarial_valuationSurvivalEvent
open MeasureTheory
open ActuarialValuation
theorem solution {Ω : Type*} [MeasurableSpace Ω] (K : Ω → ℕ) (hK : Measurable K) (t : ℕ)
    :
    MeasurableSet (valuationSurvivalEvent K t) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold valuationSurvivalEvent; first | fun_prop | continuity | measurability | simp_all | aesop)
