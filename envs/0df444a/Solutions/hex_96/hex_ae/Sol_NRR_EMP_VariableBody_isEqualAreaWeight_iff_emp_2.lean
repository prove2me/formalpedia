-- Prove2me | solution 2 for NRR.EMP.VariableBody.isEqualAreaWeight_iff_emp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:37:24.44577+00:00
-- url     : https://prove2.me/submissions/13445554-3f1f-4a28-8999-65fb56e32944

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
theorem solution
    (hA : 0 < A) (C : BodySpace K A) (s : Config n) (w : Fin n → ℝ) :
    IsEqualAreaWeight hA C s w ↔ EMP.IsEqualAreaWeight (solidBody hA C) s.pts w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
