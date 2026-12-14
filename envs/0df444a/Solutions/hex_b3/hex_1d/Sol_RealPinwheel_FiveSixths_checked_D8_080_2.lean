-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_080
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.858991+00:00
-- url     : https://prove2.me/submissions/e73fe53e-968e-4627-bc3d-839f5551c2c1

import Definitions.hex_9e.hex_66.Def_RealPinwheel_FiveSixths_WitnessD8_080
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_080 j) = true ∧ (witnessD8_080 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
