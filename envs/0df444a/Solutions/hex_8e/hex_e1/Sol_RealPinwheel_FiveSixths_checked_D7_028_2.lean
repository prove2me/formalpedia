-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_028
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:12.591327+00:00
-- url     : https://prove2.me/submissions/fb5c46e9-f08e-4db1-8c2a-d694ec7f427f

import Definitions.hex_c9.hex_29.Def_RealPinwheel_FiveSixths_WitnessD7_028
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 17, witnessCheck (witnessD7_028 j) = true ∧ (witnessD7_028 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
