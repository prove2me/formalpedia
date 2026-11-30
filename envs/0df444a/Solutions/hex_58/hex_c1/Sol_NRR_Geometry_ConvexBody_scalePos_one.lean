-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.scalePos_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:51:53.938726+00:00
-- url     : https://prove2.me/submissions/5cc8d6fc-f866-43c1-b710-dc2a91eed811

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
attribute [local ext] NRR.Geometry.ConvexBody.ext
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe


attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    K.scalePos 1 zero_lt_one = K := by
  ext x
  rw [scalePos_carrier]
  simp
end NRR.Geometry.ConvexBody
