-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D6_010
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.623585+00:00
-- url     : https://prove2.me/submissions/b052e1d2-d3bd-4441-8fe5-b35f3b2b680d

import Definitions.hex_f1.hex_5a.Def_RealPinwheel_FiveSixths_WitnessD6_010
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 35, witnessCheck (witnessD6_010 j) = true ∧ (witnessD6_010 j).length ≤ 64 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
