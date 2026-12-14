-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_173
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:43.167468+00:00
-- url     : https://prove2.me/submissions/e75620fb-b0b9-43c2-9acf-97eb08e3abc9

import Definitions.hex_c1.hex_d6.Def_RealPinwheel_FiveSixths_WitnessD8_173
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 18, witnessCheck (witnessD8_173 j) = true ∧ (witnessD8_173 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
