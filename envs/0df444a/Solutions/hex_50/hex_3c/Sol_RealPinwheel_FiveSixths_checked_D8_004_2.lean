-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_004
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:13.79106+00:00
-- url     : https://prove2.me/submissions/c8afbe22-961c-446a-ba01-dad541cb403c

import Definitions.hex_ad.hex_9b.Def_RealPinwheel_FiveSixths_WitnessD8_004
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 2, witnessCheck (witnessD8_004 j) = true ∧ (witnessD8_004 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
