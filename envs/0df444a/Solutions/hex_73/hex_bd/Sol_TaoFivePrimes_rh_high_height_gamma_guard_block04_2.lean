-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_guard_block04
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:41.909933+00:00
-- url     : https://prove2.me/submissions/25082a55-5078-48b4-8e6c-4069f758b51b

import Mathlib
import Definitions.hex_ff.hex_a9.Def_TaoFivePrimes_RHHighGammaArithmetic
import Theorems.hex_98.hex_42.Thm_TaoFivePrimes_rh_high_height_gamma_guard_block03
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 4096 ≤ i → i < 5120 → RHHighGammaGuards.guard (RHHighGammaArithmetic.compute i)=true := by
  first | rfl | decide
