-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_D7_047
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:11.554118+00:00
-- url     : https://prove2.me/submissions/234714d3-7204-45d9-b4b3-752c16d51c48

import Definitions.hex_2e.hex_25.Def_RealPinwheel_FiveSixths_WitnessD7_047
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 26, witnessCheck (witnessD7_047 j) = true ∧ (witnessD7_047 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
