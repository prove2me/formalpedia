-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_096
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.683775+00:00
-- url     : https://prove2.me/submissions/c5b8b63f-a101-4459-be67-3c012ab5913d

import Definitions.hex_14.hex_c3.Def_RealPinwheel_FiveSixths_WitnessD8_096
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_096 j) = true ∧ (witnessD8_096 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
