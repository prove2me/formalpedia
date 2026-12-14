-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_057
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.765119+00:00
-- url     : https://prove2.me/submissions/21b06e30-d64b-4d6d-8310-815b645401f7

import Definitions.hex_e9.hex_87.Def_RealPinwheel_FiveSixths_WitnessD7_057
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 31, witnessCheck (witnessD7_057 j) = true ∧ (witnessD7_057 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
