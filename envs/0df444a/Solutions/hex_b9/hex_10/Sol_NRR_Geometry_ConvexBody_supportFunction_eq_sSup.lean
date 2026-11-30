-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_eq_sSup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:52:33.034306+00:00
-- url     : https://prove2.me/submissions/9e589c56-9937-4abc-a57e-f17b34f0a14f

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (u : E) :
    supportFunction K u = sSup ((fun x : E => (inner ℝ x u : ℝ)) '' (K : Set E)) :=
  rfl
end NRR.Geometry.ConvexBody
