-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.540249+00:00
-- url     : https://prove2.me/submissions/418b0ae0-3ee7-40d6-8bba-ae6e20aa10d4

import Definitions.hex_01.hex_8f.Def_RealPinwheel_FiveSixths_WitnessD8_002
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 1, witnessCheck (witnessD8_002 j) = true ∧ (witnessD8_002 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
