-- Prove2me | solution 1 for O3.stage9Kappa_mul_theta_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:46.47356+00:00
-- url     : https://prove2.me/submissions/11cfdc7b-3568-4520-87a1-378a9b0233c4

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Theorems.hex_c8.hex_41.Thm_O3_stage9Theta_pos
import Theorems.hex_11.hex_5e.Thm_O3_stage9Kappa_of_pos

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {n i : ℕ} (hi : 1 ≤ i) :
    stage9Kappa n i * (stage9Theta n i) ^ 2 =
      (stage9Theta n 0) ^ 2 / 2 := by
  rw [stage9Kappa_of_pos (lt_of_lt_of_le Nat.zero_lt_one hi)]
  have htheta := stage9Theta_pos n i
  field_simp [htheta.ne']
end O3
