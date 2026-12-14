-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_147
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:46.276479+00:00
-- url     : https://prove2.me/submissions/aaa0f4f8-1020-40c6-a3f6-ec5a0c862108

import Definitions.hex_ed.hex_3b.Def_RealPinwheel_FiveSixths_WitnessD8_147
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 15, witnessCheck (witnessD8_147 j) = true ∧ (witnessD8_147 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
