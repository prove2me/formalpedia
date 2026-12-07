-- Prove2me | solution 2 for O3.belowWeight_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:34.930643+00:00
-- url     : https://prove2.me/submissions/34129ed6-9976-496f-97a9-337b82f44118

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_06.hex_23.Def_O3_BelowTwo
set_option autoImplicit true
open O3
theorem solution (M tau : ℝ) :
    belowWeight M tau 1 = 1 / M := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
