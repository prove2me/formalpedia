-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_160
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:44.460298+00:00
-- url     : https://prove2.me/submissions/49c2e0d0-b937-4101-afcf-dfa3d7a5eec1

import Definitions.hex_15.hex_b3.Def_RealPinwheel_FiveSixths_WitnessD8_160
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD8_160 j) = true ∧ (witnessD8_160 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
