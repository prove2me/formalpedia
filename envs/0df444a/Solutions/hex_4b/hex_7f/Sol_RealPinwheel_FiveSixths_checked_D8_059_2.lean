-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_059
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.870482+00:00
-- url     : https://prove2.me/submissions/9a0851cc-ceab-4be5-8705-1fd3aa3d9644

import Definitions.hex_0e.hex_ee.Def_RealPinwheel_FiveSixths_WitnessD8_059
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_059 j) = true ∧ (witnessD8_059 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
