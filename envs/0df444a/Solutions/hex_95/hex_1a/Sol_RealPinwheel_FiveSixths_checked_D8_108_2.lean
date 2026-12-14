-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_108
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.021339+00:00
-- url     : https://prove2.me/submissions/e40c9d2d-1c39-49b9-9a2f-5591b3864522

import Definitions.hex_83.hex_1e.Def_RealPinwheel_FiveSixths_WitnessD8_108
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_108 j) = true ∧ (witnessD8_108 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
