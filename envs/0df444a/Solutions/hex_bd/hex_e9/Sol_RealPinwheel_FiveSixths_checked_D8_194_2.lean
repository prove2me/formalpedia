-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_194
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.926126+00:00
-- url     : https://prove2.me/submissions/16141417-b743-4c31-94ba-ccecf4feb9b5

import Definitions.hex_ac.hex_2d.Def_RealPinwheel_FiveSixths_WitnessD8_194
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 22, witnessCheck (witnessD8_194 j) = true ∧ (witnessD8_194 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
