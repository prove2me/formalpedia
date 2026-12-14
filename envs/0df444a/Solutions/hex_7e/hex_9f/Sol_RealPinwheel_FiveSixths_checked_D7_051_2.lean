-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_051
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.305941+00:00
-- url     : https://prove2.me/submissions/0b5e7b86-3606-43a4-93fe-00d1cd9d1b8e

import Definitions.hex_5b.hex_a0.Def_RealPinwheel_FiveSixths_WitnessD7_051
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 27, witnessCheck (witnessD7_051 j) = true ∧ (witnessD7_051 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
