-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_036
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:03.362186+00:00
-- url     : https://prove2.me/submissions/7ed1c1a0-733f-4155-b28e-903da207066f

import Definitions.hex_b5.hex_9b.Def_RealPinwheel_FiveSixths_WitnessD8_036
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_036 j) = true ∧ (witnessD8_036 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
