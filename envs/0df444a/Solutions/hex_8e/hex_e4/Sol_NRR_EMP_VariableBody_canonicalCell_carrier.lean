-- Prove2me | solution 1 for NRR.EMP.VariableBody.canonicalCell_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:43:43.564972+00:00
-- url     : https://prove2.me/submissions/c67d5c47-5916-4572-9394-74952fbe8b7f

import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_d2.hex_9e.Def_NRR_EMP_VariableBody_NormalizedWeightContinuity
import Definitions.hex_b9.hex_b9.Def_NRR_EMP_VariableBody_CanonicalCell

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
omit [CompactSpace X]
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (z : BodySpace K A × X) (i : Fin n) :
    ((canonicalCell sites hA hn z i).body : Set Plane) =
      cellSet hA z.1 (sites z.2)
        (normalizedWeight hA hn z.1 (sites z.2)) i :=
  rfl
end NRR.EMP.VariableBody
