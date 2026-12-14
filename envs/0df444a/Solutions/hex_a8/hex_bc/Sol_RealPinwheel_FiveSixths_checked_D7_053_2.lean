-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_053
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.295653+00:00
-- url     : https://prove2.me/submissions/3600fd27-d215-4c8a-99d1-b8835c60bf36

import Definitions.hex_72.hex_b0.Def_RealPinwheel_FiveSixths_WitnessD7_053
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 29, witnessCheck (witnessD7_053 j) = true ∧ (witnessD7_053 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
