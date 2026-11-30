-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.finiteHalfspaceIntersection_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:21:39.560407+00:00
-- url     : https://prove2.me/submissions/0126aedf-ed95-44ca-a009-dc533c6cf340

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity

set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
variable {ι : Type*}
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody Plane) (u : ι → Plane) (c : ι → ℝ) :
    finiteHalfspaceIntersection K u c ⊆ (K : Set Plane) :=
  Set.inter_subset_left
end NRR.Geometry.ConvexBody
