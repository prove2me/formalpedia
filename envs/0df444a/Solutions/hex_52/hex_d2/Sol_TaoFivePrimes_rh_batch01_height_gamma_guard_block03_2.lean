-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_guard_block03
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.212865+00:00
-- url     : https://prove2.me/submissions/38cc878f-a151-44d2-990d-b38dae3f3524

import Mathlib
import Definitions.hex_56.hex_ba.Def_TaoFivePrimes_RHBatch01GammaArithmetic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 3072 ≤ i → i < 4096 → RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true := by
  first | rfl | decide
