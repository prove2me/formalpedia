-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_060
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.807252+00:00
-- url     : https://prove2.me/submissions/1b51845a-5e28-4166-83ec-ed5f3895e839

import Definitions.hex_b4.hex_50.Def_RealPinwheel_FiveSixths_WitnessD8_060
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_060 j) = true ∧ (witnessD8_060 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
