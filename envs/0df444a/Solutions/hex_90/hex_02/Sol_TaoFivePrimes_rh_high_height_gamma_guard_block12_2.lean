-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_guard_block12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:41.959557+00:00
-- url     : https://prove2.me/submissions/7944a49a-d54b-4846-b02a-dd887416a1cf

import Mathlib
import Definitions.hex_ff.hex_a9.Def_TaoFivePrimes_RHHighGammaArithmetic
import Theorems.hex_79.hex_c7.Thm_TaoFivePrimes_rh_high_height_gamma_guard_block11
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 12288 ≤ i → i < 13312 → RHHighGammaGuards.guard (RHHighGammaArithmetic.compute i)=true := by
  first | rfl | decide
