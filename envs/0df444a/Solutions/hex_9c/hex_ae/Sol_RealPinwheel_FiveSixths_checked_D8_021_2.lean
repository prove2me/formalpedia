-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_021
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.434592+00:00
-- url     : https://prove2.me/submissions/9a90473a-cd22-46fe-aabc-5faebc60aaed

import Definitions.hex_41.hex_a9.Def_RealPinwheel_FiveSixths_WitnessD8_021
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 4, witnessCheck (witnessD8_021 j) = true ∧ (witnessD8_021 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
