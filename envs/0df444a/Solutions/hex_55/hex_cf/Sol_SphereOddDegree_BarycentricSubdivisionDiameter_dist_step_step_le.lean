-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.dist_step_step_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:01.077063+00:00
-- url     : https://prove2.me/submissions/00292a36-124d-4da6-9421-c87be453a745

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Theorems.hex_bd.hex_49.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_ratio_le_contractionFactor
import Theorems.hex_4b.hex_a6.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_dist_step_step_le_aux

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) (V : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) (l l' : Fin (n + 1)) :
    dist (stepVertices n V π l) (stepVertices n V π l')
      ≤ contractionFactor n * Metric.diam (Set.range V) := by
  by_cases h : l ≤ l'
  · refine le_trans (dist_step_step_le_aux _ _ _ _ _ h) ?_
    exact mul_le_mul_of_nonneg_right (ratio_le_contractionFactor (Nat.le_of_lt_succ (Fin.is_lt l'))) (Metric.diam_nonneg)
  · rw [dist_comm]
    have h' : l' ≤ l := le_of_not_ge h
    refine le_trans (dist_step_step_le_aux n V π l' l h') ?_
    exact mul_le_mul_of_nonneg_right (ratio_le_contractionFactor (Nat.le_of_lt_succ l.isLt)) Metric.diam_nonneg
end SphereOddDegree.BarycentricSubdivisionDiameter
