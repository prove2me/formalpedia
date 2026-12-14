-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_112
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.031479+00:00
-- url     : https://prove2.me/submissions/dddaf72d-9316-4342-b583-b145c5ccd640

import Definitions.hex_10.hex_ff.Def_RealPinwheel_FiveSixths_WitnessD8_112
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_112 j) = true ∧ (witnessD8_112 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
