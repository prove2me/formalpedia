-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_177
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.591483+00:00
-- url     : https://prove2.me/submissions/0426e67c-18ba-4875-a61c-409d937234b4

import Definitions.hex_30.hex_a0.Def_RealPinwheel_FiveSixths_WitnessD8_177
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD8_177 j) = true ∧ (witnessD8_177 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
