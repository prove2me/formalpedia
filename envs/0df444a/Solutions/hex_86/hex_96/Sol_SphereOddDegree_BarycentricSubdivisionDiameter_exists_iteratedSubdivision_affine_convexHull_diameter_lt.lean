-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.exists_iteratedSubdivision_affine_convexHull_diameter_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:18:21.240194+00:00
-- url     : https://prove2.me/submissions/9981db61-d019-4db4-9099-571460a6df40

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Theorems.hex_10.hex_b0.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_exists_iteratedSubdivision_affine_diameter_lt

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) (eps : ℝ)
    (heps : 0 < eps) :
    ∃ N : ℕ, ∀ (πs : Fin N → Equiv.Perm (Fin (n + 1))),
      Metric.diam (convexHull ℝ (Set.range (iterVertices n N πs (stdVerts n)))) < eps := by
  obtain ⟨N, hN⟩ := exists_iteratedSubdivision_affine_diameter_lt n eps heps
  exact ⟨N, fun πs => by rw [convexHull_diam]; exact hN πs⟩
end SphereOddDegree.BarycentricSubdivisionDiameter
