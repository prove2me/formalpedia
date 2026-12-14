-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_217
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:20.192165+00:00
-- url     : https://prove2.me/submissions/ff388ed4-6336-4c62-b17d-8dca3f886b60

import Definitions.hex_34.hex_2b.Def_RealPinwheel_FiveSixths_WitnessD8_217
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 26, witnessCheck (witnessD8_217 j) = true ∧ (witnessD8_217 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
