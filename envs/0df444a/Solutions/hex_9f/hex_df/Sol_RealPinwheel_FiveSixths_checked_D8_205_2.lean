-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_205
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.326908+00:00
-- url     : https://prove2.me/submissions/8204d3a7-0343-44d7-b8d4-b7c9915dd49a

import Definitions.hex_2c.hex_37.Def_RealPinwheel_FiveSixths_WitnessD8_205
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD8_205 j) = true ∧ (witnessD8_205 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
