-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_236
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.843486+00:00
-- url     : https://prove2.me/submissions/14cb28a0-c6ff-4126-ba67-91b33795e289

import Definitions.hex_e8.hex_9c.Def_RealPinwheel_FiveSixths_WitnessD8_236
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 33, witnessCheck (witnessD8_236 j) = true ∧ (witnessD8_236 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
