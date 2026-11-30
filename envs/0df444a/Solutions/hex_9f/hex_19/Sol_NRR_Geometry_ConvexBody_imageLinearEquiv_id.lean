-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.imageLinearEquiv_id
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:53:14.821299+00:00
-- url     : https://prove2.me/submissions/c83b6875-cc4f-4e1c-ac27-a4ba834beca0

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe


attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    K.imageLinearEquiv (ContinuousLinearEquiv.refl ℝ E) = K := by
  ext x
  simp only [imageLinearEquiv_carrier, ContinuousLinearEquiv.coe_refl', Set.image_id]
end NRR.Geometry.ConvexBody
