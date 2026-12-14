-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_031
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.316705+00:00
-- url     : https://prove2.me/submissions/1e44c3fd-1ebe-4c36-9c7d-e57260b75ddf

import Definitions.hex_38.hex_b5.Def_RealPinwheel_FiveSixths_WitnessD7_031
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD7_031 j) = true ∧ (witnessD7_031 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
