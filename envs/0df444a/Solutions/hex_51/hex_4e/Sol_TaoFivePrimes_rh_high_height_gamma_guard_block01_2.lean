-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_guard_block01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.020419+00:00
-- url     : https://prove2.me/submissions/5b8265bc-24f4-45c9-81ab-16fc5c975c79

import Mathlib
import Definitions.hex_ff.hex_a9.Def_TaoFivePrimes_RHHighGammaArithmetic
import Theorems.hex_b0.hex_af.Thm_TaoFivePrimes_rh_high_height_gamma_guard_block00
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 1024 ≤ i → i < 2048 → RHHighGammaGuards.guard (RHHighGammaArithmetic.compute i)=true := by
  first | rfl | decide
