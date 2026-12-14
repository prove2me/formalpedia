-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_082
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:10.510242+00:00
-- url     : https://prove2.me/submissions/0a49ca17-db87-46d6-a44f-73f58e4b4f91

import Definitions.hex_dd.hex_59.Def_RealPinwheel_FiveSixths_WitnessD8_082
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD8_082 j) = true ∧ (witnessD8_082 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
