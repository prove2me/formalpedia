-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_041
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.828554+00:00
-- url     : https://prove2.me/submissions/e10047a0-6cd0-45de-9b74-111dc7d80425

import Definitions.hex_2b.hex_86.Def_RealPinwheel_FiveSixths_WitnessD7_041
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD7_041 j) = true ∧ (witnessD7_041 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
