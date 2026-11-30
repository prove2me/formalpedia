-- Prove2me | solution 1 for O3.stage9Theta_ordinary_equation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:36:48.823473+00:00
-- url     : https://prove2.me/submissions/d5555cf3-8a22-4174-b78c-f9ba2a1db380

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_f1.hex_60.Thm_O3_stage9Theta_of_pos
import Theorems.hex_a4.hex_38.Thm_O3_thetaStep_equation


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    (stage9Theta n i) ^ 2 - stage9Theta n i =
      (stage9Theta n (i + 1)) ^ 2 := by
  have hip : 0 < i := lt_of_lt_of_le Nat.zero_lt_one hi
  have hisp : 0 < i + 1 := by omega
  rw [stage9Theta_of_pos hip, stage9Theta_of_pos hisp]
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  rw [hsub, ogmgThetaTail]
  exact thetaStep_equation _
end O3
