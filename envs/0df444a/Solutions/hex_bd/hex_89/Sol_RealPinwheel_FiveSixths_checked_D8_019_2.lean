-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_019
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.904601+00:00
-- url     : https://prove2.me/submissions/5769e7e5-07d2-4f84-a06d-33ddb94ab3d2

import Definitions.hex_f4.hex_94.Def_RealPinwheel_FiveSixths_WitnessD8_019
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 4, witnessCheck (witnessD8_019 j) = true ∧ (witnessD8_019 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
