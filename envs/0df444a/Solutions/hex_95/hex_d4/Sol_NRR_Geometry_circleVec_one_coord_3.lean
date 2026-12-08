-- Prove2me | solution 3 for NRR.Geometry.circleVec_one_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:44:08.753356+00:00
-- url     : https://prove2.me/submissions/af8628ee-8d22-4151-bda5-b6a8dc9f766d

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory
theorem solution (θ : ℝ) :
    circleVec θ 1 = Real.sin θ := by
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
  | (try unfold circleVec; try unfold Real.sin; first | rfl | ring | abel | norm_num | simp_all | grind)
