-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_058
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.904564+00:00
-- url     : https://prove2.me/submissions/cb81cac5-23d4-4abc-a0f0-9cec6624777f

import Definitions.hex_3a.hex_42.Def_RealPinwheel_FiveSixths_WitnessD8_058
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_058 j) = true ∧ (witnessD8_058 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
