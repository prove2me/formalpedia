-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_067
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:43:53.756487+00:00
-- url     : https://prove2.me/submissions/546858c7-2e10-4a63-b08b-40506c2a4d37

import Definitions.hex_3a.hex_e4.Def_RealPinwheel_FiveSixths_WitnessD8_067
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 8, witnessCheck (witnessD8_067 j) = true ∧ (witnessD8_067 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
