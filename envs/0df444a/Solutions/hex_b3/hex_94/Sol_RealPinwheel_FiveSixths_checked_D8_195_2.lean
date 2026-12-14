-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_195
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:00.71819+00:00
-- url     : https://prove2.me/submissions/91577668-62fd-4ff1-ac4d-d4ded9d540b6

import Definitions.hex_0b.hex_94.Def_RealPinwheel_FiveSixths_WitnessD8_195
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 22, witnessCheck (witnessD8_195 j) = true ∧ (witnessD8_195 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
