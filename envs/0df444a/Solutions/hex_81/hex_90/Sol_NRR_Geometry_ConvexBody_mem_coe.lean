-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.mem_coe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T09:32:47.317087+00:00
-- url     : https://prove2.me/submissions/c99739fd-e04e-4de2-898f-b45b3efbf026

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (x : E) :
    x ∈ (K : Set E) ↔ x ∈ K := Iff.rfl
end NRR.Geometry.ConvexBody
