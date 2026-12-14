-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_211
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.350506+00:00
-- url     : https://prove2.me/submissions/7ac336f6-df0f-4b6f-8754-b9ca35740cc2

import Definitions.hex_62.hex_66.Def_RealPinwheel_FiveSixths_WitnessD8_211
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD8_211 j) = true ∧ (witnessD8_211 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
