-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_guard_block11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.585523+00:00
-- url     : https://prove2.me/submissions/e6314b1a-beee-458c-a228-cbe351d49d8e

import Mathlib
import Definitions.hex_56.hex_ba.Def_TaoFivePrimes_RHBatch01GammaArithmetic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 11264 ≤ i → i < 12288 → RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true := by
  first | rfl | decide
