-- Prove2me | solution 1 for NRR.Geometry.planarPerimeter_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:24:31.812001+00:00
-- url     : https://prove2.me/submissions/1a87c6f3-66d9-429b-8a95-0fec5377605a

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Theorems.hex_c2.hex_f1.Thm_NRR_Geometry_ConvexBody_widthFunction_pos
import Theorems.hex_12.hex_07.Thm_NRR_Geometry_ConvexBody_continuous_widthFunction
import Theorems.hex_28.hex_aa.Thm_NRR_Geometry_ConvexBody_widthFunction_nonneg
import Theorems.hex_93.hex_a7.Thm_NRR_Geometry_continuous_circleVec


set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody
namespace NRR.Geometry
theorem _root_.solution
    (K : ConvexBody Plane) :
    0 < planarPerimeter K := by
  refine' mul_pos ( by norm_num ) ( _ );
  apply intervalIntegral.integral_pos;
  · positivity;
  · exact Continuous.continuousOn ( by exact continuous_widthFunction K |> Continuous.comp <| continuous_circleVec );
  · exact fun x hx => ConvexBody.widthFunction_nonneg K _;
  · exact ⟨ 0, ⟨ le_rfl, Real.two_pi_pos.le ⟩, ConvexBody.widthFunction_pos _ <| by norm_num [ circleVec ] ⟩
end NRR.Geometry
