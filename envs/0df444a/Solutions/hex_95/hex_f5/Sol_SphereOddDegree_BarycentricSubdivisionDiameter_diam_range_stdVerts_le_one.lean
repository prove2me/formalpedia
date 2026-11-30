-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.diam_range_stdVerts_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:55.679815+00:00
-- url     : https://prove2.me/submissions/71ed3825-0615-4f62-9e44-7ae1c396aaac

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) :
    Metric.diam (Set.range (stdVerts n)) ≤ 1 := by
  refine' le_trans ( Metric.diam_mono _ _ ) _;
  exact stdSimplex ℝ ( Fin ( n + 1 ) );
  · exact Set.range_subset_iff.mpr fun i => single_mem_stdSimplex ℝ i;
  · exact bounded_stdSimplex _
  · exact diam_stdSimplex_le
end SphereOddDegree.BarycentricSubdivisionDiameter
