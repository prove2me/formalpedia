-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_054
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.902564+00:00
-- url     : https://prove2.me/submissions/333cbf68-5fa2-4563-a26d-3963a5d78c1e

import Definitions.hex_08.hex_53.Def_RealPinwheel_FiveSixths_WitnessD7_054
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 29, witnessCheck (witnessD7_054 j) = true ∧ (witnessD7_054 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
