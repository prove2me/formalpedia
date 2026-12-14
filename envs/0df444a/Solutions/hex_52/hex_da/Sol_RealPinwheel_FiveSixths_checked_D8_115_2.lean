-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_115
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:49.377898+00:00
-- url     : https://prove2.me/submissions/4de5f671-9cc4-46b7-818c-98b87bf85e21

import Definitions.hex_c9.hex_e0.Def_RealPinwheel_FiveSixths_WitnessD8_115
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_115 j) = true ∧ (witnessD8_115 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
