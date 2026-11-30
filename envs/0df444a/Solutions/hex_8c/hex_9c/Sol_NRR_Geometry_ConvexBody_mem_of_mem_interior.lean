-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.mem_of_mem_interior
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:55:29.753688+00:00
-- url     : https://prove2.me/submissions/40956dda-c2b0-4d9f-a36f-ecb291643182

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Theorems.hex_f0.hex_65.Thm_NRR_Geometry_ConvexBody_interior_subset

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) {x : E}
    (hx : x ∈ interior (K : Set E)) :
    x ∈ (K : Set E) :=
  K.interior_subset hx
end NRR.Geometry.ConvexBody
