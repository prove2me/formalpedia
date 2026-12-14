-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_208
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.335516+00:00
-- url     : https://prove2.me/submissions/7ad4c240-f246-4b6d-b755-68e0a75de2e4

import Definitions.hex_a5.hex_5c.Def_RealPinwheel_FiveSixths_WitnessD8_208
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD8_208 j) = true ∧ (witnessD8_208 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
