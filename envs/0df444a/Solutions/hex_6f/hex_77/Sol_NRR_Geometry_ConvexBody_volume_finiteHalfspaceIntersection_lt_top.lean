-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.volume_finiteHalfspaceIntersection_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:39:49.128305+00:00
-- url     : https://prove2.me/submissions/be39de76-8e11-4bbc-b5c3-ee1844206a92

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
import Theorems.hex_6b.hex_99.Thm_NRR_Geometry_ConvexBody_finiteHalfspaceIntersection_subset
import Theorems.hex_95.hex_ab.Thm_NRR_Geometry_ConvexBody_area_lt_top


set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
variable {ι : Type*}
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody Plane) (u : ι → Plane) (c : ι → ℝ) :
    volume (finiteHalfspaceIntersection K u c) < ⊤ :=
  lt_of_le_of_lt (measure_mono (finiteHalfspaceIntersection_subset K u c)) K.area_lt_top
end NRR.Geometry.ConvexBody
