-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.perimeter_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:04.518595+00:00
-- url     : https://prove2.me/submissions/036fd353-bced-49ee-ab07-ffbd62f61ec6

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
import Theorems.hex_f8.hex_ff.Thm_NRR_Geometry_planarPerimeter_mono


set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution {K L : ConvexBody Plane} (h : (K : Set Plane) ⊆ (L : Set Plane)) :
    K.perimeter ≤ L.perimeter :=
  NRR.Geometry.planarPerimeter_mono h
end NRR.Geometry.ConvexBody
