-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.mem_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:32:51.393726+00:00
-- url     : https://prove2.me/submissions/8d601f1f-3b3e-4b6f-9905-2795350bec01

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (x : E) :
    x ∈ K.carrier ↔ x ∈ (K : Set E) := Iff.rfl
end NRR.Geometry.ConvexBody
