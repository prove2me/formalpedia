-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_D8_043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:03.028648+00:00
-- url     : https://prove2.me/submissions/98494e22-e905-4e89-8101-b90ac429bc2b

import Definitions.hex_24.hex_a8.Def_RealPinwheel_FiveSixths_WitnessD8_043
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_043 j) = true ∧ (witnessD8_043 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
