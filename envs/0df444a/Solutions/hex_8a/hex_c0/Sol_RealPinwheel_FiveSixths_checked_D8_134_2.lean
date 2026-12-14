-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_134
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.020299+00:00
-- url     : https://prove2.me/submissions/47231ee8-3786-4ff8-8ff8-0fde8cfdb78b

import Definitions.hex_23.hex_07.Def_RealPinwheel_FiveSixths_WitnessD8_134
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD8_134 j) = true ∧ (witnessD8_134 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
