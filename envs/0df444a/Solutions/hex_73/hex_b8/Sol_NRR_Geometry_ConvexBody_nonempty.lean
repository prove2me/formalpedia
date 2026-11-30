-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:59.238206+00:00
-- url     : https://prove2.me/submissions/25394d66-24e7-4151-8395-cd7942668344

import Mathlib
import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) : (K : Set E).Nonempty :=
  K.interior_nonempty.mono interior_subset
end NRR.Geometry.ConvexBody
