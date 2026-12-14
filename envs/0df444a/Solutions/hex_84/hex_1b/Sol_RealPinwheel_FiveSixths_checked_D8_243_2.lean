-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_243
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.497943+00:00
-- url     : https://prove2.me/submissions/c53eaed6-d36d-4c80-84c4-19994b0f3bca

import Definitions.hex_8a.hex_7e.Def_RealPinwheel_FiveSixths_WitnessD8_243
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 41, witnessCheck (witnessD8_243 j) = true ∧ (witnessD8_243 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
