-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_049
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.460803+00:00
-- url     : https://prove2.me/submissions/0b9e4d6c-3a83-4625-820c-2425f010d99e

import Definitions.hex_c5.hex_44.Def_RealPinwheel_FiveSixths_WitnessD7_049
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD7_049 j) = true ∧ (witnessD7_049 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
