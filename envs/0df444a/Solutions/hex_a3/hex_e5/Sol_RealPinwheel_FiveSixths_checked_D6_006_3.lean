-- Prove2me | solution 3 for RealPinwheel.FiveSixths.checked_D6_006
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.634747+00:00
-- url     : https://prove2.me/submissions/5bc0693e-b803-4283-a5b5-6af80f8fba85

import Definitions.hex_9a.hex_92.Def_RealPinwheel_FiveSixths_WitnessD6_006
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 29, witnessCheck (witnessD6_006 j) = true ∧ (witnessD6_006 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
