-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_zero_direction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:12:40.731952+00:00
-- url     : https://prove2.me/submissions/025ca69e-08bc-40dc-baae-e921040f279d

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_supportFunction_le
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe



set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    supportFunction K 0 = 0 := by
  apply le_antisymm
  · exact K.supportFunction_le (fun x _ => by simp)
  · obtain ⟨x, hx⟩ := K.nonempty
    have := K.inner_le_supportFunction (x := x) (u := 0) hx
    simpa using this
end NRR.Geometry.ConvexBody
