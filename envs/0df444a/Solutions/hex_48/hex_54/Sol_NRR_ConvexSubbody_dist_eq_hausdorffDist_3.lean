-- Prove2me | solution 3 for NRR.ConvexSubbody.dist_eq_hausdorffDist
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:56:55.920662+00:00
-- url     : https://prove2.me/submissions/05f75a28-168c-4604-b295-bc16b8faa2bb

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Plane; first | rfl | ring | abel | norm_num | simp_all | grind)
