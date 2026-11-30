-- Prove2me | solution 1 for NRR.ConvexSubbody.dist_eq_hausdorffDist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:17:17.553216+00:00
-- url     : https://prove2.me/submissions/88aeee4b-713c-4a4e-8acc-a04674a9becb

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology

set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C D : ConvexSubbody K) :
    dist C D = Metric.hausdorffDist (C.body : Set Plane) (D.body : Set Plane) := by
  rw [ConvexBody.hausdorffDist_coe]
  rfl
end NRR.ConvexSubbody
