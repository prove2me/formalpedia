-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_188
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.999826+00:00
-- url     : https://prove2.me/submissions/29bc0b6e-c5cf-4387-abbd-050e50aa7c8e

import Definitions.hex_42.hex_86.Def_RealPinwheel_FiveSixths_WitnessD8_188
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD8_188 j) = true ∧ (witnessD8_188 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
