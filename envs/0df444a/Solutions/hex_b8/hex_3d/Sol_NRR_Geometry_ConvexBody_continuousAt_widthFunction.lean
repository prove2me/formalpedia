-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.continuousAt_widthFunction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:13.367808+00:00
-- url     : https://prove2.me/submissions/a27c864d-1da4-408d-86ec-9f920b6298fc

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Theorems.hex_12.hex_07.Thm_NRR_Geometry_ConvexBody_continuous_widthFunction

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (u : E) :
    ContinuousAt (fun v : E => widthFunction K v) u :=
  K.continuous_widthFunction.continuousAt
end NRR.Geometry.ConvexBody
