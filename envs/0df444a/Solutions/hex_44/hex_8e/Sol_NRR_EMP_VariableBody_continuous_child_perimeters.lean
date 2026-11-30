-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_child_perimeters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:42.173401+00:00
-- url     : https://prove2.me/submissions/d0fcef0b-6add-44c4-8ce2-9d95a8395641

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
import Theorems.hex_0f.hex_9d.Thm_NRR_EMP_VariableBody_continuous_child_perimeter

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
namespace NRR.EMP.VariableBody
theorem _root_.solution :
    Continuous fun z : BodySpace K A × X =>
      fun i =>
        (BodySpace.toGeometryConvexBody
          (child sites hA hn z i)
          (child_lower_bound_pos hA hn)).perimeter :=
  continuous_pi (fun i => continuous_child_perimeter sites hA hn i)
end NRR.EMP.VariableBody
