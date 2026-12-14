-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_202
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:00.784147+00:00
-- url     : https://prove2.me/submissions/70141354-8836-4df9-b946-5e3fe09a57ce

import Definitions.hex_9a.hex_3a.Def_RealPinwheel_FiveSixths_WitnessD8_202
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 23, witnessCheck (witnessD8_202 j) = true ∧ (witnessD8_202 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
