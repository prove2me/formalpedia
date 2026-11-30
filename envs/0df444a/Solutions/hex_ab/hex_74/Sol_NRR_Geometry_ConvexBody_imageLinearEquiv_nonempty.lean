-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.imageLinearEquiv_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:56:03.965132+00:00
-- url     : https://prove2.me/submissions/9038a26a-b5c0-43c1-a959-b766ae21a610

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    ((K.imageLinearEquiv e : ConvexBody F) : Set F).Nonempty :=
  (K.imageLinearEquiv e).nonempty
end NRR.Geometry.ConvexBody
