-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.binom_one_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:02:27.118014+00:00
-- url     : https://prove2.me/submissions/d2c1247b-00ca-46d2-ba61-461c6de479b7

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_04.hex_b1.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_zero_right

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | k + 1 => by unfold binom; rw [binom_zero_right, solution k]; omega
