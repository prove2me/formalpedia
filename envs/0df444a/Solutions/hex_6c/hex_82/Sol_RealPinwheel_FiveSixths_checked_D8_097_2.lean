-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_097
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.512612+00:00
-- url     : https://prove2.me/submissions/b78eaaeb-e969-4cea-94cc-91b17c00ad5f

import Definitions.hex_fb.hex_e7.Def_RealPinwheel_FiveSixths_WitnessD8_097
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_097 j) = true ∧ (witnessD8_097 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
