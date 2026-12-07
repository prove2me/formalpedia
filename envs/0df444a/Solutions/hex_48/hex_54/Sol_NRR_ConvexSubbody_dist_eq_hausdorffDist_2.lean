-- Prove2me | solution 2 for NRR.ConvexSubbody.dist_eq_hausdorffDist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:03.675129+00:00
-- url     : https://prove2.me/submissions/b819bc7f-be88-43b6-be68-3b5e5e934e54

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
theorem solution (C D : ConvexSubbody K) :
    dist C D = Metric.hausdorffDist (C.body : Set Plane) (D.body : Set Plane) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
