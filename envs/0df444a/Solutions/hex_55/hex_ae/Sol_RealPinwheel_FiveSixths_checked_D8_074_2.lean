-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_074
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:54.113298+00:00
-- url     : https://prove2.me/submissions/58d3f0c3-a7ca-429f-9217-c3d85bc883dc

import Definitions.hex_32.hex_3e.Def_RealPinwheel_FiveSixths_WitnessD8_074
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 9, witnessCheck (witnessD8_074 j) = true ∧ (witnessD8_074 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
