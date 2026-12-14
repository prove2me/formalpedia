-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_005
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.563677+00:00
-- url     : https://prove2.me/submissions/68d1696a-6190-46a6-a16d-683b23abae48

import Definitions.hex_a6.hex_77.Def_RealPinwheel_FiveSixths_WitnessD8_005
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 2, witnessCheck (witnessD8_005 j) = true ∧ (witnessD8_005 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
