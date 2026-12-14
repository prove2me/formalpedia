-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_192
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.840456+00:00
-- url     : https://prove2.me/submissions/cf4c34fc-a5c5-4dad-8809-c534760f1934

import Definitions.hex_4f.hex_43.Def_RealPinwheel_FiveSixths_WitnessD8_192
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 21, witnessCheck (witnessD8_192 j) = true ∧ (witnessD8_192 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
