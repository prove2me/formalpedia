-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_P9_285
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:18.886192+00:00
-- url     : https://prove2.me/submissions/d28960db-351f-4ec2-b234-8b6595b911c0

import Definitions.hex_00.hex_e7.Def_RealPinwheel_FiveSixths_WitnessP9_285
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 44, witnessCheck (witnessP9_285 j) = true ∧ (witnessP9_285 j).length ≤ 1800 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
