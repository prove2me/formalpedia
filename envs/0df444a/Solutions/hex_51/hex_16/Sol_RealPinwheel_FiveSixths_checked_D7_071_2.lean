-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_071
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:09.047398+00:00
-- url     : https://prove2.me/submissions/de820c2d-ed12-44d4-8da3-b70b2ea91a44

import Definitions.hex_ed.hex_e5.Def_RealPinwheel_FiveSixths_WitnessD7_071
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 58, witnessCheck (witnessD7_071 j) = true ∧ (witnessD7_071 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
