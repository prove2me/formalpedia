-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_076
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:54.113581+00:00
-- url     : https://prove2.me/submissions/d9c5b60f-978c-4403-ba23-f96d00f48df2

import Definitions.hex_58.hex_ca.Def_RealPinwheel_FiveSixths_WitnessD8_076
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_076 j) = true ∧ (witnessD8_076 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
