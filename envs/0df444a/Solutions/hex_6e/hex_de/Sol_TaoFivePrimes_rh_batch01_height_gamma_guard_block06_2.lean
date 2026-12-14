-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_guard_block06
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.135328+00:00
-- url     : https://prove2.me/submissions/498ef6be-0671-4758-a670-dd320e49e92f

import Mathlib
import Definitions.hex_56.hex_ba.Def_TaoFivePrimes_RHBatch01GammaArithmetic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 6144 ≤ i → i < 7168 → RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true := by
  first | rfl | decide
