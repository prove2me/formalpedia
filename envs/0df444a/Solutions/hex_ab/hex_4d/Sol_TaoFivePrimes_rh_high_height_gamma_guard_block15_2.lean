-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_guard_block15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.004841+00:00
-- url     : https://prove2.me/submissions/1db8fb67-8a24-4097-888d-045038c2f406

import Mathlib
import Definitions.hex_ff.hex_a9.Def_TaoFivePrimes_RHHighGammaArithmetic
import Theorems.hex_1e.hex_d7.Thm_TaoFivePrimes_rh_high_height_gamma_guard_block14
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 15360 ≤ i → i < 16384 → RHHighGammaGuards.guard (RHHighGammaArithmetic.compute i)=true := by
  first | rfl | decide
