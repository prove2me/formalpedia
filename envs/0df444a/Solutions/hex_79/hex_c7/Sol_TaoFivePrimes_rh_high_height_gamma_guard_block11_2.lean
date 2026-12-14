-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_guard_block11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.196204+00:00
-- url     : https://prove2.me/submissions/f78a2a2e-12d9-411d-bb2b-5a11be482a4c

import Mathlib
import Definitions.hex_ff.hex_a9.Def_TaoFivePrimes_RHHighGammaArithmetic
import Theorems.hex_11.hex_aa.Thm_TaoFivePrimes_rh_high_height_gamma_guard_block10
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 11264 ≤ i → i < 12288 → RHHighGammaGuards.guard (RHHighGammaArithmetic.compute i)=true := by
  first | rfl | decide
