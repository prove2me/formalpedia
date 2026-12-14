-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_023
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.781169+00:00
-- url     : https://prove2.me/submissions/07da164e-2108-4d46-87ca-81a4972f5ffc

import Definitions.hex_13.hex_62.Def_RealPinwheel_FiveSixths_WitnessD7_023
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD7_023 j) = true ∧ (witnessD7_023 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
