-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_guard_block03
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:41.972439+00:00
-- url     : https://prove2.me/submissions/08ff11c4-5c30-401e-8df1-ebcf0aa8a8bb

import Mathlib
import Definitions.hex_ff.hex_a9.Def_TaoFivePrimes_RHHighGammaArithmetic
import Theorems.hex_51.hex_a7.Thm_TaoFivePrimes_rh_high_height_gamma_guard_block02
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 3072 ≤ i → i < 4096 → RHHighGammaGuards.guard (RHHighGammaArithmetic.compute i)=true := by
  first | rfl | decide
