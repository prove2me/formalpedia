-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_068
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:57.867643+00:00
-- url     : https://prove2.me/submissions/4887d0a7-15e9-4408-8e11-a4041c7c392b

import Definitions.hex_c3.hex_11.Def_RealPinwheel_FiveSixths_WitnessD8_068
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_068 j) = true ∧ (witnessD8_068 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
