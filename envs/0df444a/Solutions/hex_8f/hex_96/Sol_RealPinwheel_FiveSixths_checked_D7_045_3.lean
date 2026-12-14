-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_D7_045
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.561185+00:00
-- url     : https://prove2.me/submissions/c11a47ad-4ba7-4c7d-825a-7d521ca8300b

import Definitions.hex_88.hex_7f.Def_RealPinwheel_FiveSixths_WitnessD7_045
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 25, witnessCheck (witnessD7_045 j) = true ∧ (witnessD7_045 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
