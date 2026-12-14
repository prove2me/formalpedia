-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_016
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.193799+00:00
-- url     : https://prove2.me/submissions/ee1dd63f-4129-4aa5-b8ba-9eeeb9780dae

import Definitions.hex_9f.hex_d5.Def_RealPinwheel_FiveSixths_WitnessD7_016
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD7_016 j) = true ∧ (witnessD7_016 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
