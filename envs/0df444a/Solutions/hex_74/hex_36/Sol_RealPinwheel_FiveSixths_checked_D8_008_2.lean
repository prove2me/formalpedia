-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_008
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.526151+00:00
-- url     : https://prove2.me/submissions/20d057ac-74bc-4739-b042-c119a22f72c6

import Definitions.hex_2a.hex_a4.Def_RealPinwheel_FiveSixths_WitnessD8_008
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 2, witnessCheck (witnessD8_008 j) = true ∧ (witnessD8_008 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
