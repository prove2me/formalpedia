-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_070
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.470778+00:00
-- url     : https://prove2.me/submissions/5b8edf46-d313-4816-a009-0b4138af6351

import Definitions.hex_d7.hex_b1.Def_RealPinwheel_FiveSixths_WitnessD7_070
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 53, witnessCheck (witnessD7_070 j) = true ∧ (witnessD7_070 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
