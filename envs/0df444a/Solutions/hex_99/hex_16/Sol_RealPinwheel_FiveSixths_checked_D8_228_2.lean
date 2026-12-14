-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_228
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.521158+00:00
-- url     : https://prove2.me/submissions/9e98c98c-56dd-400a-8fad-4df2d281c40a

import Definitions.hex_49.hex_38.Def_RealPinwheel_FiveSixths_WitnessD8_228
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 29, witnessCheck (witnessD8_228 j) = true ∧ (witnessD8_228 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
