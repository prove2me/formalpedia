-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.rm1_odd_krawtchouk_tightness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:36:24.674909+00:00
-- url     : https://prove2.me/submissions/ae5b0c49-4f0e-4939-92bc-5293391a17b7

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_e7.hex_98.Thm_Airr_8DCR4W_DerandSunflowerSharp_hadamard_krawtchouk_tightness

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (m : Nat) :
    2 * sumBinom (2 ^ m - 1) 1 = 2 ^ (m + 1) := by
  rw [hadamard_krawtchouk_tightness m, Nat.pow_succ, Nat.mul_comm]
