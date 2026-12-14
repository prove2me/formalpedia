-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_069
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:54.09802+00:00
-- url     : https://prove2.me/submissions/f513578e-9a3c-4494-8c54-61ef167e6562

import Definitions.hex_46.hex_85.Def_RealPinwheel_FiveSixths_WitnessD8_069
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_069 j) = true ∧ (witnessD8_069 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
