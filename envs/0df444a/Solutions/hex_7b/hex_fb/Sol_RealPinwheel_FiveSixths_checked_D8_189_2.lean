-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_189
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:41.976634+00:00
-- url     : https://prove2.me/submissions/7dba6a7d-6d72-4139-93a5-1f597b32995b

import Definitions.hex_3a.hex_e4.Def_RealPinwheel_FiveSixths_WitnessD8_189
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD8_189 j) = true ∧ (witnessD8_189 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
