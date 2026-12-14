-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_098
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.660688+00:00
-- url     : https://prove2.me/submissions/820b35f5-ce39-42f5-88af-50b9989a82cf

import Definitions.hex_ab.hex_93.Def_RealPinwheel_FiveSixths_WitnessD8_098
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 11, witnessCheck (witnessD8_098 j) = true ∧ (witnessD8_098 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
