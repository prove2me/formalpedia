-- Prove2me | solution 1 for UCConvexHull.OneUC.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:50.204404+00:00
-- url     : https://prove2.me/submissions/b80ce7a6-1f18-472b-8cf0-d79924bdcdc0

import Mathlib
import Definitions.hex_86.hex_26.Def_UCConvexHull_OneUC_HullTools

open UCConvexHull.OneUC

theorem solution {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) (K : Finset (Fin n))
    (hconv : Convex ℝ (conSet f)) (hclosed : IsClosed (conSet f))
    (h23 : ∀ c : Fin n → ℝ, supportInf (miRestriction f K) c = lagDual f c) :
    conSet f = closure (convexHull ℝ (miRestriction f K)) := by
  refine Set.Subset.antisymm ?_ (closure_minimal (convexHull_min (fun _ hz => hz.1) hconv) hclosed)
  intro x hx
  -- Every feasible point bounds the dual value from above.
  have weak (c : Fin n → ℝ) : lagDual f c ≤ ((c ⬝ᵥ x : ℝ) : EReal) := by
    unfold lagDual
    refine iSup_le fun μ => iSup_le fun hμ => iInf_le_of_le x ?_
    apply EReal.coe_le_coe_iff.mpr
    apply add_le_of_nonpos_right
    exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hμ i) (hx i)
  by_contra hxout
  obtain ⟨L, a, hxa, ha⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ (miRestriction f K)).closure isClosed_closure hxout
  let c : Fin n → ℝ := fun i => L (fun j => if i = j then 1 else 0)
  have hL (y : Fin n → ℝ) : L y = c ⬝ᵥ y := by
    rw [dotProduct_comm]
    exact LinearMap.pi_apply_eq_sum_univ L.toLinearMap y
  have lower : (a : EReal) ≤ supportInf (miRestriction f K) c := by
    unfold supportInf
    refine le_iInf fun y => le_iInf fun hy => EReal.coe_le_coe_iff.mpr ?_
    rw [← hL y]
    exact (ha y (subset_closure (subset_convexHull ℝ _ hy))).le
  rw [h23 c] at lower
  rw [hL x] at hxa
  exact hxa.not_ge (EReal.coe_le_coe_iff.mp (lower.trans (weak c)))
