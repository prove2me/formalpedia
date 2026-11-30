-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.dist_step_step_le_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:41.471579+00:00
-- url     : https://prove2.me/submissions/ba40cc4a-ba4c-4c29-af23-2ec3086af431

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Theorems.hex_20.hex_59.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_dist_vertex_step_le

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) (V : Fin (n + 1) → E)
    (π : Equiv.Perm (Fin (n + 1))) (l l' : Fin (n + 1)) (hll : l ≤ l') :
    dist (stepVertices n V π l) (stepVertices n V π l')
      ≤ (l'.val : ℝ) / (l'.val + 1) * Metric.diam (Set.range V) := by
  set D := Metric.diam (Set.range V)
  set s := Finset.Iic l
  have hs : s.card = l.val + 1 := by
    simp [s]
  have h_step : stepVertices n V π l - stepVertices n V π l' = (l.val + 1 : ℝ)⁻¹ • ∑ i ∈ s, (V (π i) - stepVertices n V π l') := by
    rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, hs, ← Nat.cast_smul_eq_nsmul ℝ,
      Nat.cast_add, Nat.cast_one, inv_smul_smul₀ (by positivity : (l.val : ℝ) + 1 ≠ 0)]
    rfl
  have h_dist : ∀ i ∈ s, ‖V (π i) - stepVertices n V π l'‖ ≤ (l'.val : ℝ) / (l'.val + 1) * D := by
    intro i hi
    have := dist_vertex_step_le n V π l' i (le_trans (Finset.mem_Iic.mp hi) hll)
    simpa [dist_eq_norm] using this
  rw [dist_eq_norm, h_step, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  have h_sum_le := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_dist) (by positivity : 0 ≤ (l.val + 1 : ℝ)⁻¹)
  refine le_trans h_sum_le ?_
  simp only [Finset.sum_const, nsmul_eq_mul, hs]
  push_cast
  have : (l.val + 1 : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ this, one_mul]
end SphereOddDegree.BarycentricSubdivisionDiameter
