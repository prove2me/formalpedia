-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_101
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.11622+00:00
-- url     : https://prove2.me/submissions/fb25908c-5aec-4bc5-a395-9b237ee88188

import Definitions.hex_4b.hex_70.Def_RealPinwheel_FiveSixths_WitnessD8_101
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_101 j) = true ∧ (witnessD8_101 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
