-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_186
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.907265+00:00
-- url     : https://prove2.me/submissions/f31382d7-ab56-444b-9375-508818867885

import Definitions.hex_3b.hex_ba.Def_RealPinwheel_FiveSixths_WitnessD8_186
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD8_186 j) = true ∧ (witnessD8_186 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
