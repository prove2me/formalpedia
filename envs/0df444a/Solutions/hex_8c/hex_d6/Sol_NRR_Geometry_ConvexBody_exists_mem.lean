-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.exists_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:37.784163+00:00
-- url     : https://prove2.me/submissions/c7c873bc-88a0-415e-93e9-2e62847c3245

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    ∃ x : E, x ∈ (K : Set E) :=
  K.nonempty
end NRR.Geometry.ConvexBody
