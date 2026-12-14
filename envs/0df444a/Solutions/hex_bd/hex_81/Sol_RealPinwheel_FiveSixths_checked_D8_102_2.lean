-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_102
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.153805+00:00
-- url     : https://prove2.me/submissions/389e2471-f8f3-4437-b839-b0edea901f5d

import Definitions.hex_45.hex_a1.Def_RealPinwheel_FiveSixths_WitnessD8_102
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_102 j) = true ∧ (witnessD8_102 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
