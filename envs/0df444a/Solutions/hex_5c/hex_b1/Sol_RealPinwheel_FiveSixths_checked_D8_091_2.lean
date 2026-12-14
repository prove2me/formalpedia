-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_091
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.733824+00:00
-- url     : https://prove2.me/submissions/0c400c82-e228-4399-a01c-33a92a864844

import Definitions.hex_c3.hex_66.Def_RealPinwheel_FiveSixths_WitnessD8_091
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_091 j) = true ∧ (witnessD8_091 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
