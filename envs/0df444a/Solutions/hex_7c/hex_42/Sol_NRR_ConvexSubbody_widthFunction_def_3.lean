-- Prove2me | solution 3 for NRR.ConvexSubbody.widthFunction_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:25:10.310882+00:00
-- url     : https://prove2.me/submissions/b868105e-8288-48df-b16f-2d8d0a41b0ec

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
theorem solution (C : ConvexSubbody K) (u : Plane) :
    C.widthFunction u = C.supportFunction u + C.supportFunction (-u) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold C.widthFunction; try unfold C.supportFunction; first | rfl | simp_all | ring | omega | grind | aesop)
