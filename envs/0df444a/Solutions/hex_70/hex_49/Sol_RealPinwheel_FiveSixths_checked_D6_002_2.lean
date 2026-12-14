-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_002
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.793884+00:00
-- url     : https://prove2.me/submissions/e85c1416-5c09-4a5f-860a-4c014fc06557

import Definitions.hex_19.hex_06.Def_RealPinwheel_FiveSixths_WitnessD6_002
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 21, witnessCheck (witnessD6_002 j) = true ∧ (witnessD6_002 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
