-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.792031+00:00
-- url     : https://prove2.me/submissions/0e68c35e-107f-40f5-bead-d820d5281997

import Definitions.hex_2d.hex_83.Def_RealPinwheel_FiveSixths_WitnessD7_004
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD7_004 j) = true ∧ (witnessD7_004 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
