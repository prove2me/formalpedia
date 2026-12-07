-- Prove2me | solution 2 for Newton.adjointAd2_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:43.875482+00:00
-- url     : https://prove2.me/submissions/734d15d8-91e6-433e-910d-8695e95f82a8

import Definitions.hex_5b.hex_3c.Def_Newton_Gauge_LieAlgebra
import Definitions.hex_f2.hex_7d.Def_Newton_Gauge_StructureConstants
set_option autoImplicit false
open Matrix
open Newton
variable {N : ℕ}
theorem solution (A B : SuNAlgebra N) :
    adjointAd2 A B = ⁅A, ⁅A, B⁆⁆ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
