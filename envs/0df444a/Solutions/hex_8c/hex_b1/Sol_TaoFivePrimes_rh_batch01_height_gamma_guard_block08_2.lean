-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_guard_block08
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.228397+00:00
-- url     : https://prove2.me/submissions/b404be27-3757-49a6-a5d0-9531778b5372

import Mathlib
import Definitions.hex_56.hex_ba.Def_TaoFivePrimes_RHBatch01GammaArithmetic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 8192 ≤ i → i < 9216 → RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true := by
  first | rfl | decide
