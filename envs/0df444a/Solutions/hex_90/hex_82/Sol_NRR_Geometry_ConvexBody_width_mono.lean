-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.width_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:10:27.66144+00:00
-- url     : https://prove2.me/submissions/eaacb733-0c74-4ae4-b00e-7b052478bf04

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Theorems.hex_c6.hex_e6.Thm_NRR_Geometry_ConvexBody_widthFunction_mono


set_option autoImplicit true
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution {K L : ConvexBody Plane} (h : (K : Set Plane) ⊆ (L : Set Plane)) (u : Plane) :
    K.width u ≤ L.width u :=
  widthFunction_mono h u
end NRR.Geometry.ConvexBody
