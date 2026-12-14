-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_018
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.182302+00:00
-- url     : https://prove2.me/submissions/b2869280-7956-4c1d-a17a-b3ced0f55012

import Definitions.hex_0f.hex_bc.Def_RealPinwheel_FiveSixths_WitnessD7_018
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 14, witnessCheck (witnessD7_018 j) = true ∧ (witnessD7_018 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
