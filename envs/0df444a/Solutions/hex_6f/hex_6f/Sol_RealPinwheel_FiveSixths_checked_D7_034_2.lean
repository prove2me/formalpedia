-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_034
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.140056+00:00
-- url     : https://prove2.me/submissions/79e9aa75-2ca9-44f7-89c9-24ffc99891c6

import Definitions.hex_a0.hex_45.Def_RealPinwheel_FiveSixths_WitnessD7_034
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD7_034 j) = true ∧ (witnessD7_034 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
