-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.continuousOn_supportFunction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:59.905887+00:00
-- url     : https://prove2.me/submissions/ffad5a49-f6d0-49c0-8cc0-b52aaf69e75b

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
import Theorems.hex_e7.hex_d9.Thm_NRR_Geometry_ConvexBody_continuous_supportFunction

set_option autoImplicit true
set_option linter.unusedVariables false
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (s : Set E) :
    ContinuousOn (fun u : E => supportFunction K u) s :=
  K.continuous_supportFunction.continuousOn
end NRR.Geometry.ConvexBody
