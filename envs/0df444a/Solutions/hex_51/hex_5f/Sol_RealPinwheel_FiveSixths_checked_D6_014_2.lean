-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_014
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:06.97648+00:00
-- url     : https://prove2.me/submissions/84630292-61a4-4508-b143-22f5865232fb

import Definitions.hex_46.hex_c1.Def_RealPinwheel_FiveSixths_WitnessD6_014
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 52, witnessCheck (witnessD6_014 j) = true ∧ (witnessD6_014 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
