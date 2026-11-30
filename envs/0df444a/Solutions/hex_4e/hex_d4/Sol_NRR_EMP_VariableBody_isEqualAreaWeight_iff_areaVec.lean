-- Prove2me | solution 1 for NRR.EMP.VariableBody.isEqualAreaWeight_iff_areaVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:32:56.851654+00:00
-- url     : https://prove2.me/submissions/8cea31fa-9acf-4ef5-87e8-e23b5a1a9bb1

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (hA : 0 < A) (C : BodySpace K A) (s : Config n) (w : Fin n → ℝ) :
    IsEqualAreaWeight hA C s w ↔ ∀ i, areaVec hA C s w i = targetArea C n :=
  Iff.rfl
end NRR.EMP.VariableBody
