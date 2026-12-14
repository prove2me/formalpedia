-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_037
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.14952+00:00
-- url     : https://prove2.me/submissions/1901960b-5431-4173-8932-0e330d54fa55

import Definitions.hex_59.hex_9d.Def_RealPinwheel_FiveSixths_WitnessD7_037
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 21, witnessCheck (witnessD7_037 j) = true ∧ (witnessD7_037 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
