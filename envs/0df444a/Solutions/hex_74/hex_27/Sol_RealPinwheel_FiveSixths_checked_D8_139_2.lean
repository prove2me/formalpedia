-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_139
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:47.50048+00:00
-- url     : https://prove2.me/submissions/0c6836ff-f934-44d7-826c-5de337e0af9e

import Definitions.hex_90.hex_63.Def_RealPinwheel_FiveSixths_WitnessD8_139
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD8_139 j) = true ∧ (witnessD8_139 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
