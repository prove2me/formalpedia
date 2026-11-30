-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.mem_cutLowerClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:46:58.557487+00:00
-- url     : https://prove2.me/submissions/6b2bad0b-7d50-4534-9534-594352bfbe36

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (u : E) (t : ℝ)
    (hInt : (interior ((K : Set E) ∩ lowerClosedHalfspace u t)).Nonempty) (x : E) :
    x ∈ (K.cutLowerClosed u t hInt : Set E) ↔
      x ∈ (K : Set E) ∧ inner ℝ u x ≤ t := Iff.rfl
end NRR.Geometry.ConvexBody
