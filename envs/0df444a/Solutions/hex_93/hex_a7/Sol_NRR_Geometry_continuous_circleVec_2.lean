-- Prove2me | solution 2 for NRR.Geometry.continuous_circleVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:05:50.57914+00:00
-- url     : https://prove2.me/submissions/5b8feb09-9982-49c1-8aae-3db6699bf498

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory
theorem solution : Continuous circleVec := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold circleVec; first | fun_prop | continuity | measurability | simp_all | aesop)
