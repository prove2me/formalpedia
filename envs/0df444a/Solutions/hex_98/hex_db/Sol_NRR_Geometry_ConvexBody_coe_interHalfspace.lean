-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.coe_interHalfspace
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:57:32.068937+00:00
-- url     : https://prove2.me/submissions/29e16e05-a524-4e28-a930-dd9e42c9b182

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace

set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody Plane) (u : Plane) (c : ℝ)
    (hInt : (interior ((K : Set Plane) ∩ NRR.Halfspace.of u c)).Nonempty) :
    (K.interHalfspace u c hInt : Set Plane) =
      (K : Set Plane) ∩ NRR.Halfspace.of u c := rfl
end NRR.Geometry.ConvexBody
