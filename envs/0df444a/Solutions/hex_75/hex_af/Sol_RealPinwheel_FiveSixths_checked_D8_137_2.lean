-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_137
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:47.809735+00:00
-- url     : https://prove2.me/submissions/5a02c057-e145-4c4e-a2b3-ad3d1bbcbb66

import Definitions.hex_10.hex_e8.Def_RealPinwheel_FiveSixths_WitnessD8_137
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD8_137 j) = true ∧ (witnessD8_137 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
