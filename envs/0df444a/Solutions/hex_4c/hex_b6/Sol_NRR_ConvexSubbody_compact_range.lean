-- Prove2me | solution 1 for NRR.ConvexSubbody.compact_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:05:05.518713+00:00
-- url     : https://prove2.me/submissions/823b0e02-36d7-4dea-a742-a440ca5bac26

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness

set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : C(X, ConvexSubbody K)) :
    IsCompact (Set.range f) :=
  isCompact_range f.continuous
end NRR.ConvexSubbody
