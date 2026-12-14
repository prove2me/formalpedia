-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_136
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:47.992489+00:00
-- url     : https://prove2.me/submissions/eafd89ed-39ad-4348-8338-2397396dc51e

import Definitions.hex_3e.hex_12.Def_RealPinwheel_FiveSixths_WitnessD8_136
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD8_136 j) = true ∧ (witnessD8_136 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
