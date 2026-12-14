-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_182
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:42.489844+00:00
-- url     : https://prove2.me/submissions/7fad75ea-5179-494a-80bb-2f0b1b24537e

import Definitions.hex_52.hex_2e.Def_RealPinwheel_FiveSixths_WitnessD8_182
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 19, witnessCheck (witnessD8_182 j) = true ∧ (witnessD8_182 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
