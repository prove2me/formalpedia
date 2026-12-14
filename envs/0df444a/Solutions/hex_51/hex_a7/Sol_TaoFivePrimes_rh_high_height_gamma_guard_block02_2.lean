-- Prove2me | solution 2 for TaoFivePrimes.rh_high_height_gamma_guard_block02
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T01:53:42.012666+00:00
-- url     : https://prove2.me/submissions/d068edc9-b3f9-463b-89da-8e8ed2c9dfca

import Mathlib
import Definitions.hex_ff.hex_a9.Def_TaoFivePrimes_RHHighGammaArithmetic
import Theorems.hex_51.hex_4e.Thm_TaoFivePrimes_rh_high_height_gamma_guard_block01
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
  ∀ i : Nat, 2048 ≤ i → i < 3072 → RHHighGammaGuards.guard (RHHighGammaArithmetic.compute i)=true := by
  first | rfl | decide
