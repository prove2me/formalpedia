-- Prove2me | solution 1 for NRR.Geometry.continuous_planarPerimeter_integrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:04:20.750996+00:00
-- url     : https://prove2.me/submissions/3b9c5ad4-b76e-441b-bf7d-ff80caeca76f

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Theorems.hex_12.hex_07.Thm_NRR_Geometry_ConvexBody_continuous_widthFunction
import Theorems.hex_93.hex_a7.Thm_NRR_Geometry_continuous_circleVec


set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody
namespace NRR.Geometry
theorem _root_.solution
    (K : ConvexBody Plane) :
    Continuous fun θ : ℝ => widthFunction K (circleVec θ) :=
  K.continuous_widthFunction.comp continuous_circleVec
end NRR.Geometry
