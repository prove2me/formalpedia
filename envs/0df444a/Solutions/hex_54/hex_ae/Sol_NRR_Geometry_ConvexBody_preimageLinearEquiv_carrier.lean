-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:40.459747+00:00
-- url     : https://prove2.me/submissions/7406b90b-d13a-40c9-97e4-6d2ff13d2ffc

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe


attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody F) (e : E ≃L[ℝ] F) :
    ((K.preimageLinearEquiv e : ConvexBody E) : Set E) = e ⁻¹' (K : Set F) := by
  rw [preimageLinearEquiv, imageLinearEquiv_carrier,
    ContinuousLinearEquiv.image_eq_preimage_symm, ContinuousLinearEquiv.symm_symm]
end NRR.Geometry.ConvexBody
