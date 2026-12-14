-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_038
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.915733+00:00
-- url     : https://prove2.me/submissions/97ec5958-9804-40f4-b7a6-215e7ed595ab

import Definitions.hex_36.hex_3a.Def_RealPinwheel_FiveSixths_WitnessD8_038
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_038 j) = true ∧ (witnessD8_038 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
