-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_guard_block01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.385367+00:00
-- url     : https://prove2.me/submissions/2408604f-b9e4-46c2-8bc2-a44bd240cba5

import Mathlib
import Definitions.hex_56.hex_ba.Def_TaoFivePrimes_RHBatch01GammaArithmetic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 1024 ≤ i → i < 2048 → RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true := by
  first | rfl | decide
