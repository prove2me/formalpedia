-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D5_000
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:16.496587+00:00
-- url     : https://prove2.me/submissions/4f82dc75-6933-4b04-955b-d97e31ffda68

import Definitions.hex_28.hex_17.Def_RealPinwheel_FiveSixths_WitnessD5_000
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 36, witnessCheck (witnessD5_000 j) = true ∧ (witnessD5_000 j).length ≤ 32 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
