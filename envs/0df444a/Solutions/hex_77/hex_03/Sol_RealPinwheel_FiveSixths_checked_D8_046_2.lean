-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_046
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.883201+00:00
-- url     : https://prove2.me/submissions/2a045650-ea35-454c-a514-203ef5ffe650

import Definitions.hex_d8.hex_4d.Def_RealPinwheel_FiveSixths_WitnessD8_046
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_046 j) = true ∧ (witnessD8_046 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
