-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_040
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:03.013478+00:00
-- url     : https://prove2.me/submissions/5ffd1c1a-1114-48d7-aba6-3bfbb7f4e919

import Definitions.hex_3a.hex_c6.Def_RealPinwheel_FiveSixths_WitnessD8_040
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 6, witnessCheck (witnessD8_040 j) = true ∧ (witnessD8_040 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
