-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_110
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:49.945477+00:00
-- url     : https://prove2.me/submissions/a2821376-9612-4350-8f5f-ba382a9f8bae

import Definitions.hex_81.hex_57.Def_RealPinwheel_FiveSixths_WitnessD8_110
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 12, witnessCheck (witnessD8_110 j) = true ∧ (witnessD8_110 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
