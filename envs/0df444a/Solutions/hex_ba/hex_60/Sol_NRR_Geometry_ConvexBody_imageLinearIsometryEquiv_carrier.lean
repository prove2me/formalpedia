-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:44:18.027074+00:00
-- url     : https://prove2.me/submissions/517d0991-8e14-434c-a1f1-3416afb7cb5c

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (e : E ≃ₗᵢ[ℝ] F) :
    (K.imageLinearIsometryEquiv e : Set F) = e '' (K : Set E) := rfl
end NRR.Geometry.ConvexBody
