-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D5_003
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:14.266683+00:00
-- url     : https://prove2.me/submissions/d6f103cb-46cc-495f-8a20-0812c9aa197a

import Definitions.hex_d7.hex_16.Def_RealPinwheel_FiveSixths_WitnessD5_003
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 69, witnessCheck (witnessD5_003 j) = true ∧ (witnessD5_003 j).length ≤ 32 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
