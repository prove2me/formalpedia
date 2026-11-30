-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.translate_translate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:39.672838+00:00
-- url     : https://prove2.me/submissions/54506362-40a7-4b11-a11d-98cf2dada691

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe



set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (v w : E) :
    (K.translate v).translate w = K.translate (w + v) := by
  ext x
  rw [translate_carrier, translate_carrier, translate_carrier, Set.image_image]
  simp only [add_assoc]
end NRR.Geometry.ConvexBody
