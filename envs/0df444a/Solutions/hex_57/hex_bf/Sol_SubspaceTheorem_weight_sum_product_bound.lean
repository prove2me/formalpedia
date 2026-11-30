-- Prove2me | solution 1 for SubspaceTheorem.weight_sum_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-27T11:00:05.846715+00:00
-- url     : https://prove2.me/submissions/57bc7e49-c740-43bf-9451-5d421aa184a9

import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

-- Target: SubspaceTheorem.weight_sum_product_bound (57bf1ef1-cf09-5bd5-941b-e7cf182c44fa)
theorem solution
    (m : ℕ) (H : ℝ) (hH : 1 < H)
    (e : Fin m → ℝ) (η : ℝ) (hη : 0 < η)
    (hsum : ∑ i : Fin m, e i ≤ -η) :
    ∏ i : Fin m, H ^ e i ≤ H ^ (-η) := by
  have _ := hη
  have hH_pos : 0 < H := by linarith
  -- Key identity: ∏ H^(e i) = H^(∑ e i)
  have hprod_eq : ∀ (k : ℕ) (f : Fin k → ℝ),
      ∏ i : Fin k, H ^ f i = H ^ ∑ i : Fin k, f i := by
    intro k
    induction k with
    | zero => simp [Real.rpow_zero]
    | succ k ih =>
      intro f
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih (fun i => f i.succ),
          ← Real.rpow_add hH_pos]
  rw [hprod_eq]
  exact Real.rpow_le_rpow_of_exponent_le hH.le hsum
