-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_046
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.643911+00:00
-- url     : https://prove2.me/submissions/5426915d-f512-42d6-994b-53378b6699e3

import Definitions.hex_57.hex_65.Def_RealPinwheel_FiveSixths_WitnessD7_046
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD7_046 j) = true ∧ (witnessD7_046 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
