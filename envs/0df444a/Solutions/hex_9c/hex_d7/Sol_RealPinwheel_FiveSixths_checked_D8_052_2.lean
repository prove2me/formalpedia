-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_052
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:02.876515+00:00
-- url     : https://prove2.me/submissions/aab03a50-9c84-4205-aca1-2bce801d8a87

import Definitions.hex_e0.hex_5e.Def_RealPinwheel_FiveSixths_WitnessD8_052
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 7, witnessCheck (witnessD8_052 j) = true ∧ (witnessD8_052 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
