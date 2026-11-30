-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.stepVertices_diam_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:40:36.594516+00:00
-- url     : https://prove2.me/submissions/e97f681c-0437-49a2-a404-7c34f194af41

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Theorems.hex_f9.hex_18.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_contractionFactor_nonneg
import Theorems.hex_55.hex_cf.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_dist_step_step_le

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) (V : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) :
    Metric.diam (Set.range (stepVertices n V π))
      ≤ contractionFactor n * Metric.diam (Set.range V) := by
  refine Metric.diam_le_of_forall_dist_le
    (mul_nonneg (contractionFactor_nonneg n) (Metric.diam_nonneg)) ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact dist_step_step_le n V π a b
end SphereOddDegree.BarycentricSubdivisionDiameter
