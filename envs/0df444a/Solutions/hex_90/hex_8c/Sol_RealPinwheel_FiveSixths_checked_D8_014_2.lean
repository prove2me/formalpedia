-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_014
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.910177+00:00
-- url     : https://prove2.me/submissions/6f550b5b-c83b-445d-9be7-e5c443263c00

import Definitions.hex_1b.hex_aa.Def_RealPinwheel_FiveSixths_WitnessD8_014
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 3, witnessCheck (witnessD8_014 j) = true ∧ (witnessD8_014 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
