-- Prove2me | solution 1 for NRR.EMP.VariableBody.child_body
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:47:27.109567+00:00
-- url     : https://prove2.me/submissions/72b9734e-b751-419c-8c7b-49e1a7f37c6f

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
omit [CompactSpace X]
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (z : BodySpace K A × X) (i : Fin n) :
    (child sites hA hn z i).body = canonicalCell sites hA hn z i :=
  rfl
end NRR.EMP.VariableBody
