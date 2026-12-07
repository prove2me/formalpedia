-- Prove2me | solution 2 for O3.stage9Kappa_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:15.474184+00:00
-- url     : https://prove2.me/submissions/e4f2a518-3820-41fd-a677-565e487834eb

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3
theorem solution (n : ℕ) : stage9Kappa n 0 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
