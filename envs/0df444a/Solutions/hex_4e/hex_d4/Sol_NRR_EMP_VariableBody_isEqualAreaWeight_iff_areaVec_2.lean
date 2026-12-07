-- Prove2me | solution 2 for NRR.EMP.VariableBody.isEqualAreaWeight_iff_areaVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:35:23.541472+00:00
-- url     : https://prove2.me/submissions/ee24b26f-42e9-4c7b-bf8d-a06a1ec292c2

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
theorem solution
    (hA : 0 < A) (C : BodySpace K A) (s : Config n) (w : Fin n → ℝ) :
    IsEqualAreaWeight hA C s w ↔ ∀ i, areaVec hA C s w i = targetArea C n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
