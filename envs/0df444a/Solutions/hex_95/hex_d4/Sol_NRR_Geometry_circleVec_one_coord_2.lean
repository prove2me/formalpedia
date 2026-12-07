-- Prove2me | solution 2 for NRR.Geometry.circleVec_one_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:57.495623+00:00
-- url     : https://prove2.me/submissions/8ee07364-6d70-4cb7-ab17-2a492ced79f0

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory
theorem solution (θ : ℝ) :
    circleVec θ 1 = Real.sin θ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
