-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_065
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.805246+00:00
-- url     : https://prove2.me/submissions/98761dd8-9a3d-4088-9fe4-2fdeb5f45a50

import Definitions.hex_b2.hex_0b.Def_RealPinwheel_FiveSixths_WitnessD7_065
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 38, witnessCheck (witnessD7_065 j) = true ∧ (witnessD7_065 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
