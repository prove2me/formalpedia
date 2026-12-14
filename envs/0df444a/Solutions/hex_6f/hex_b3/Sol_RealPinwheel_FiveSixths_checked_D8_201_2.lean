-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_201
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.353637+00:00
-- url     : https://prove2.me/submissions/c4bad73e-6cfb-4ebd-aea6-fbd4f1402fba

import Definitions.hex_43.hex_38.Def_RealPinwheel_FiveSixths_WitnessD8_201
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD8_201 j) = true ∧ (witnessD8_201 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
