-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:14.454666+00:00
-- url     : https://prove2.me/submissions/c1a6fba0-5739-4ff2-b4aa-d99649f48111

import Definitions.hex_9a.hex_5a.Def_RealPinwheel_FiveSixths_WitnessD6_000
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 16, witnessCheck (witnessD6_000 j) = true ∧ (witnessD6_000 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
