-- Prove2me | solution 3 for NRR.Geometry.circleVec_zero_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:44:08.835065+00:00
-- url     : https://prove2.me/submissions/7583b91f-a7fa-4482-b7e1-b162d4e7c282

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory
theorem solution (θ : ℝ) :
    circleVec θ 0 = Real.cos θ := by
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
  | (try unfold circleVec; try unfold Real.cos; first | rfl | ring | abel | norm_num | simp_all | grind)
