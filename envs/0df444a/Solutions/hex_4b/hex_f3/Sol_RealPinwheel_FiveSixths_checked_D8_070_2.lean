-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_070
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.909186+00:00
-- url     : https://prove2.me/submissions/daf1be93-aefa-4256-b5ac-7b9fb2780bcf

import Definitions.hex_b9.hex_a5.Def_RealPinwheel_FiveSixths_WitnessD8_070
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_070 j) = true ∧ (witnessD8_070 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
