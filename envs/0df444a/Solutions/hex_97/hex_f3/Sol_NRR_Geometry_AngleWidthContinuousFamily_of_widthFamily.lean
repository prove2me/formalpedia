-- Prove2me | solution 1 for NRR.Geometry.AngleWidthContinuousFamily.of_widthFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:22:51.824745+00:00
-- url     : https://prove2.me/submissions/b0eba5e7-691e-44b7-89ac-74006d505dbe

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Theorems.hex_93.hex_a7.Thm_NRR_Geometry_continuous_circleVec


set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]
namespace NRR.Geometry
namespace AngleWidthContinuousFamily
theorem _root_.solution
    {K : α → ConvexBody Plane} (hK : WidthContinuousFamily K) :
    AngleWidthContinuousFamily K :=
  hK.comp (continuous_fst.prodMk (continuous_circleVec.comp continuous_snd))
end AngleWidthContinuousFamily
end NRR.Geometry
