-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_guard_block15
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.570034+00:00
-- url     : https://prove2.me/submissions/5bc119df-8904-4536-a413-8e8851d5e6e4

import Mathlib
import Definitions.hex_56.hex_ba.Def_TaoFivePrimes_RHBatch01GammaArithmetic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 15360 ≤ i → i < 16384 → RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true := by
  first | rfl | decide
