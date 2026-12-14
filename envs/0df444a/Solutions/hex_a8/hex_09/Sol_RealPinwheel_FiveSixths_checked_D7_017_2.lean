-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_017
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.066595+00:00
-- url     : https://prove2.me/submissions/5d112620-1caa-4b0f-8c4e-de47b5ea696c

import Definitions.hex_e9.hex_6e.Def_RealPinwheel_FiveSixths_WitnessD7_017
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 13, witnessCheck (witnessD7_017 j) = true ∧ (witnessD7_017 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
