-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_215
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.258229+00:00
-- url     : https://prove2.me/submissions/c99d2ce5-d17f-48ad-88a2-7e3a0b2aad35

import Definitions.hex_0f.hex_a1.Def_RealPinwheel_FiveSixths_WitnessD8_215
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 26, witnessCheck (witnessD8_215 j) = true ∧ (witnessD8_215 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
