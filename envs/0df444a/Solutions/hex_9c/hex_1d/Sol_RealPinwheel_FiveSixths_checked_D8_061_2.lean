-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_061
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:58.222556+00:00
-- url     : https://prove2.me/submissions/5bb91ad8-f3fc-4271-be86-6ed7fa964452

import Definitions.hex_95.hex_8b.Def_RealPinwheel_FiveSixths_WitnessD8_061
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_061 j) = true ∧ (witnessD8_061 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
