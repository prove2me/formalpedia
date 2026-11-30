-- Prove2me | solution 1 for NRR.BodySpace.toGeometryConvexBody_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:43:43.935559+00:00
-- url     : https://prove2.me/submissions/fb3f7d43-7c94-4a16-bb17-fbd0445cad67

import Mathlib
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.BodySpace
theorem _root_.solution
    (C : BodySpace K A) (hA : 0 < A) :
    (C.toGeometryConvexBody hA).area = C.body.area :=
  rfl
end NRR.BodySpace
