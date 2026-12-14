-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_035
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:03.361696+00:00
-- url     : https://prove2.me/submissions/abfb167d-f0d3-44f7-8191-caae428cfb7b

import Definitions.hex_3d.hex_6a.Def_RealPinwheel_FiveSixths_WitnessD8_035
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_035 j) = true ∧ (witnessD8_035 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
