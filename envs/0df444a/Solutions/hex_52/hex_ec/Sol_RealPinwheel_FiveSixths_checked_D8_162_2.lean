-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_162
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.996616+00:00
-- url     : https://prove2.me/submissions/10acb4bd-e36e-4ef5-b3b2-01254a76012a

import Definitions.hex_0f.hex_3c.Def_RealPinwheel_FiveSixths_WitnessD8_162
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_162 j) = true ∧ (witnessD8_162 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
