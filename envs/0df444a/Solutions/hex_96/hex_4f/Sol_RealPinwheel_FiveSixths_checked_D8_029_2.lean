-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_029
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.141005+00:00
-- url     : https://prove2.me/submissions/357b28e2-5531-4f55-8b34-d57adde2fac8

import Definitions.hex_2a.hex_d8.Def_RealPinwheel_FiveSixths_WitnessD8_029
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_029 j) = true ∧ (witnessD8_029 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
