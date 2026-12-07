-- Prove2me | solution 2 for NRR.Halfspace.mem_halfspace
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:40.562429+00:00
-- url     : https://prove2.me/submissions/ad138444-2671-4b86-b526-f5a9d49118f0

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace
theorem solution (u x : E2) (c : ℝ) :
    x ∈ Halfspace.of u c ↔ ⟪u, x⟫ ≤ c := by 
  exact Iff.rfl
