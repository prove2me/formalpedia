-- Prove2me | solution 2 for O3.stage9Theta_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:47.896482+00:00
-- url     : https://prove2.me/submissions/674673c1-023e-47ed-a903-31b3a423fe0b

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3
theorem solution (n : ℕ) :
    stage9Theta n 0 = ogmgThetaZero n := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
