-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_008
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.334552+00:00
-- url     : https://prove2.me/submissions/95b2fb7b-79c0-49c9-bdf0-1ad41317477d

import Definitions.hex_bb.hex_29.Def_RealPinwheel_FiveSixths_WitnessD7_008
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD7_008 j) = true ∧ (witnessD7_008 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
