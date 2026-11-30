-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:47.855572+00:00
-- url     : https://prove2.me/submissions/e96c3787-9dee-4988-a693-c1eb269b359b

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    ((K.imageLinearEquiv e : ConvexBody F) : Set F) = e '' (K : Set E) := rfl
end NRR.Geometry.ConvexBody
