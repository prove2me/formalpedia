-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_mem_image
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:39.251456+00:00
-- url     : https://prove2.me/submissions/1538faa1-0c32-4db6-a0ce-0eb8ef45aa93

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (u : E) :
    supportFunction K u ∈ ((fun x : E => (inner ℝ x u : ℝ)) '' (K : Set E)) := by
  obtain ⟨x, hx, hxeq⟩ := K.exists_supportPoint u
  exact ⟨x, hx, hxeq⟩
end NRR.Geometry.ConvexBody
