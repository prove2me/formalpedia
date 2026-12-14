-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_122
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:48.666374+00:00
-- url     : https://prove2.me/submissions/b267508e-a40b-4357-a653-39a55a228734

import Definitions.hex_b8.hex_74.Def_RealPinwheel_FiveSixths_WitnessD8_122
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD8_122 j) = true ∧ (witnessD8_122 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
