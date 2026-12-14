-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_064
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.100695+00:00
-- url     : https://prove2.me/submissions/a79189d7-52e0-41ce-839a-e28ec6e4a6d0

import Definitions.hex_57.hex_f5.Def_RealPinwheel_FiveSixths_WitnessD7_064
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 36, witnessCheck (witnessD7_064 j) = true ∧ (witnessD7_064 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
