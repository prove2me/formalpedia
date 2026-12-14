-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_196
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.855742+00:00
-- url     : https://prove2.me/submissions/fa1b2da1-0f31-421d-b624-ea8ac280a6a5

import Definitions.hex_ca.hex_a0.Def_RealPinwheel_FiveSixths_WitnessD8_196
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 22, witnessCheck (witnessD8_196 j) = true ∧ (witnessD8_196 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
