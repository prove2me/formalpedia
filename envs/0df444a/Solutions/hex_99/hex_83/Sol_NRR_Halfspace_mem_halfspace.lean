-- Prove2me | solution 1 for NRR.Halfspace.mem_halfspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:57:55.723186+00:00
-- url     : https://prove2.me/submissions/ad48abde-a2ac-4a08-93fa-8dfd83f95ef4

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace

set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace
namespace NRR.Halfspace
theorem _root_.solution (u x : E2) (c : ℝ) :
    x ∈ Halfspace.of u c ↔ ⟪u, x⟫ ≤ c :=
  Geometry.mem_lowerClosedHalfspace u c x
end NRR.Halfspace
