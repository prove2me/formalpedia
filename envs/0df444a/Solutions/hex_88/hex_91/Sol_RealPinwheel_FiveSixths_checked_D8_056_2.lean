-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_056
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.880565+00:00
-- url     : https://prove2.me/submissions/65ded5a0-80d1-4bf3-9d9d-c52eb2d282c0

import Definitions.hex_71.hex_34.Def_RealPinwheel_FiveSixths_WitnessD8_056
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_056 j) = true ∧ (witnessD8_056 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
