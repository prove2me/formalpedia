-- Prove2me | solution 1 for NRR.Halfspace.of_eq_lowerClosedHalfspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:57:12.460142+00:00
-- url     : https://prove2.me/submissions/370e6505-1cbe-4525-b1e5-f3cd377ffb86

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace

set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace
namespace NRR.Halfspace
theorem _root_.solution (u : E2) (c : ℝ) :
    Halfspace.of u c = Geometry.lowerClosedHalfspace u c := rfl
end NRR.Halfspace
