-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_132
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.078671+00:00
-- url     : https://prove2.me/submissions/40b76869-9351-478f-ae01-18ca5b52c921

import Definitions.hex_51.hex_ae.Def_RealPinwheel_FiveSixths_WitnessD8_132
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_132 j) = true ∧ (witnessD8_132 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
