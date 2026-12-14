-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_116
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:49.879477+00:00
-- url     : https://prove2.me/submissions/361ef3d1-a81d-4fc4-bd9c-30d016c53199

import Definitions.hex_36.hex_63.Def_RealPinwheel_FiveSixths_WitnessD8_116
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_116 j) = true ∧ (witnessD8_116 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
