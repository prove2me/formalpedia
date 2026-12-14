-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_156
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:45.529581+00:00
-- url     : https://prove2.me/submissions/611ad211-9f64-40db-bedd-34e07a713548

import Definitions.hex_7e.hex_7c.Def_RealPinwheel_FiveSixths_WitnessD8_156
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD8_156 j) = true ∧ (witnessD8_156 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
