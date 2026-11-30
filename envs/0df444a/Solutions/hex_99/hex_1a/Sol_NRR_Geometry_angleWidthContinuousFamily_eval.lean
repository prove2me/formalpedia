-- Prove2me | solution 1 for NRR.Geometry.angleWidthContinuousFamily_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:11:40.167152+00:00
-- url     : https://prove2.me/submissions/fcbe5edc-56e2-456f-8f23-92e06f976e80

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity

set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]
namespace NRR.Geometry
theorem _root_.solution
    {K : α → ConvexBody Plane} (hK : AngleWidthContinuousFamily K) :
    Continuous fun p : α × ℝ => widthFunction (K p.1) (circleVec p.2) :=
  hK
end NRR.Geometry
