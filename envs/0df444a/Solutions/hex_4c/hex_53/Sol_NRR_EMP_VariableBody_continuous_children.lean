-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_children
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:34.170775+00:00
-- url     : https://prove2.me/submissions/d577fde1-9b88-4a4c-befa-59faf9b91d05

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
import Theorems.hex_cc.hex_5e.Thm_NRR_EMP_VariableBody_continuous_child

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
      fun i => child sites hA hn z i :=
  continuous_pi (fun i => continuous_child sites hA hn i)
end NRR.EMP.VariableBody
