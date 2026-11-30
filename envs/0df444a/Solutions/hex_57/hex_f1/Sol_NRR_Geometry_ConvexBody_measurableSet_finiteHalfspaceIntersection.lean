-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.measurableSet_finiteHalfspaceIntersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:21:53.641889+00:00
-- url     : https://prove2.me/submissions/909bf8af-dd79-4c4c-9650-ba027c4b88be

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
variable {ι : Type*}
namespace NRR.Geometry.ConvexBody
theorem _root_.solution [Countable ι]
    (K : ConvexBody Plane) (u : ι → Plane) (c : ι → ℝ) :
    MeasurableSet (finiteHalfspaceIntersection K u c) := by
  refine (K.isCompact.measurableSet).inter ?_
  exact MeasurableSet.iInter fun i =>
    (Geometry.lowerClosedHalfspace_isClosed (u i) (c i)).measurableSet
end NRR.Geometry.ConvexBody
