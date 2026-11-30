-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_le_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:01:19.776878+00:00
-- url     : https://prove2.me/submissions/655bd3c3-fbf9-4663-8739-a2cbd823d4a5

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_supportFunction_le


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) {R : ℝ}
    (hR : ∀ x ∈ (K : Set E), ‖x‖ ≤ R) (u : E) :
    supportFunction K u ≤ R * ‖u‖ := by
  apply K.supportFunction_le
  intro x hx
  calc (inner ℝ x u : ℝ) ≤ ‖x‖ * ‖u‖ := real_inner_le_norm x u
    _ ≤ R * ‖u‖ := mul_le_mul_of_nonneg_right (hR x hx) (norm_nonneg u)
end NRR.Geometry.ConvexBody
