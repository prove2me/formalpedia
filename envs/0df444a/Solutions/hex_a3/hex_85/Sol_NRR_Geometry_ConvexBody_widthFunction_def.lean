-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.widthFunction_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:52:00.263057+00:00
-- url     : https://prove2.me/submissions/9db4feef-5f1e-4357-9888-9b5fd6755c2b

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (u : E) :
    widthFunction K u = supportFunction K u + supportFunction K (-u) :=
  rfl
end NRR.Geometry.ConvexBody
