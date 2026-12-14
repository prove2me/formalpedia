-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_008
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:10.552777+00:00
-- url     : https://prove2.me/submissions/d8b46404-6e26-4a20-a41f-23e3cbde7438

import Definitions.hex_22.hex_4d.Def_RealPinwheel_FiveSixths_WitnessD6_008
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 31, witnessCheck (witnessD6_008 j) = true ∧ (witnessD6_008 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
