-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_009
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.330502+00:00
-- url     : https://prove2.me/submissions/01072035-c215-402e-88f1-4218ae755f05

import Definitions.hex_05.hex_6d.Def_RealPinwheel_FiveSixths_WitnessD6_009
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 33, witnessCheck (witnessD6_009 j) = true ∧ (witnessD6_009 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
