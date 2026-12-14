-- Prove2me | solution 2 for TaoFivePrimes.rh_batch01_height_gamma_guard_block00
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.10467+00:00
-- url     : https://prove2.me/submissions/be770f10-f6d6-4167-a4e9-611abd34cf61

import Mathlib
import Definitions.hex_56.hex_ba.Def_TaoFivePrimes_RHBatch01GammaArithmetic
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 0 ≤ i → i < 1024 → RHBatch01GammaGuards.guard (RHBatch01GammaArithmetic.compute i)=true := by
  first | rfl | decide
