-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_157
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.353482+00:00
-- url     : https://prove2.me/submissions/f2acbb0f-f1c9-4a84-9d99-a5ad9a625694

import Definitions.hex_f3.hex_70.Def_RealPinwheel_FiveSixths_WitnessD8_157
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD8_157 j) = true ∧ (witnessD8_157 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
