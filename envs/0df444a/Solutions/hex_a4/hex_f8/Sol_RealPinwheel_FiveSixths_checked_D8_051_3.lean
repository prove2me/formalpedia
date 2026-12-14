-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_D8_051
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.886868+00:00
-- url     : https://prove2.me/submissions/37590926-79db-4087-935b-2d4554384691

import Definitions.hex_16.hex_26.Def_RealPinwheel_FiveSixths_WitnessD8_051
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_051 j) = true ∧ (witnessD8_051 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
