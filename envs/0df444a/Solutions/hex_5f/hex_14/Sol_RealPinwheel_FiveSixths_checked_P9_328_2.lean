-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_P9_328
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:17.872463+00:00
-- url     : https://prove2.me/submissions/e4032e03-fac0-4e3b-aea5-c6f998334bab

import Definitions.hex_05.hex_df.Def_RealPinwheel_FiveSixths_WitnessP9_328
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 83, witnessCheck (witnessP9_328 j) = true ∧ (witnessP9_328 j).length ≤ 1800 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
