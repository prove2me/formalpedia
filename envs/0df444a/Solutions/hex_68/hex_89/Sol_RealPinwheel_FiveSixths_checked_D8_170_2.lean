-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_170
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.275606+00:00
-- url     : https://prove2.me/submissions/4cba1469-5f51-47d5-a343-aaf1756395a5

import Definitions.hex_f7.hex_36.Def_RealPinwheel_FiveSixths_WitnessD8_170
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD8_170 j) = true ∧ (witnessD8_170 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
