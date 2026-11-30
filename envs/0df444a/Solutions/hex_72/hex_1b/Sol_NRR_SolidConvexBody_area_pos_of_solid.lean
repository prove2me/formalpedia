-- Prove2me | solution 1 for NRR.SolidConvexBody.area_pos_of_solid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:03:20.590449+00:00
-- url     : https://prove2.me/submissions/86be2055-498e-4ca7-9d69-eca1e02737e3

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Theorems.hex_c0.hex_01.Thm_NRR_Geometry_ConvexBody_area_pos_of_contains_closedBall
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_exists_closedBall_subset


set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.SolidConvexBody
namespace NRR.SolidConvexBody
theorem _root_.solution (K : SolidConvexBody) : 0 < K.toConvexBody.area := by
  obtain ⟨x, r, hr, hsub⟩ := K.toConvexBody.exists_closedBall_subset
  exact Geometry.ConvexBody.area_pos_of_contains_closedBall _ hr hsub
end NRR.SolidConvexBody
