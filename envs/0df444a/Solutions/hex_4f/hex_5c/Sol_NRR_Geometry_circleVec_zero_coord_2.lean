-- Prove2me | solution 2 for NRR.Geometry.circleVec_zero_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:57.16448+00:00
-- url     : https://prove2.me/submissions/ba96ee27-a0fe-4cf0-8bbd-ac0ed0c16f02

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory
theorem solution (θ : ℝ) :
    circleVec θ 0 = Real.cos θ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
