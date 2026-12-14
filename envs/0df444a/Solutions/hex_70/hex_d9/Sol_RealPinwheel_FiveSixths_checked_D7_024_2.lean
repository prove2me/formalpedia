-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_024
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.852925+00:00
-- url     : https://prove2.me/submissions/f53a544b-bd3c-4ca2-86b9-c8f81d992822

import Definitions.hex_e5.hex_c4.Def_RealPinwheel_FiveSixths_WitnessD7_024
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD7_024 j) = true ∧ (witnessD7_024 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
