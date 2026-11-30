-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.inner_le_supportFunction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:03:58.77583+00:00
-- url     : https://prove2.me/submissions/20246de5-c013-4f62-8203-dcece6e962af

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Theorems.hex_fa.hex_9c.Thm_NRR_Geometry_ConvexBody_exists_isGreatest_image

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) {x u : E} (hx : x ∈ (K : Set E)) :
    (inner ℝ x u : ℝ) ≤ supportFunction K u := by
  obtain ⟨y, _, hgr⟩ := K.exists_isGreatest_image u
  have : supportFunction K u = inner ℝ y u := hgr.csSup_eq
  rw [this]
  exact hgr.2 ⟨x, hx, rfl⟩
end NRR.Geometry.ConvexBody
