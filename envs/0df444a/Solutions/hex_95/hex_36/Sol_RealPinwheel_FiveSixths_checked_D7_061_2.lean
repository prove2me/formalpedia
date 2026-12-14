-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_061
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.514803+00:00
-- url     : https://prove2.me/submissions/97fde1e4-b109-420b-a74b-5b99ece0084e

import Definitions.hex_31.hex_82.Def_RealPinwheel_FiveSixths_WitnessD7_061
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 33, witnessCheck (witnessD7_061 j) = true ∧ (witnessD7_061 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
