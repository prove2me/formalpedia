-- Prove2me | solution 1 for MixedPB.value_based_payment_le_satisfaction_div
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:33:43.951942+00:00
-- url     : https://prove2.me/submissions/9b51e5c3-a791-46c8-a2c4-a5c46fe15d70

import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P) (vstar : ℝ)
    (hμ : PositiveSatisfaction I μ) (hv : 0 < vstar) (i : Fin n) :
    valueBasedPayment I μ P₀ vstar i ≤ voterSatisfaction I μ i P₀ / vstar := by
  have hsat : voterSatisfaction I μ i P₀ = ∑ p ∈ P₀ ∩ I.approvals i, μ p := by
    unfold voterSatisfaction
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  rw [hsat, Finset.sum_div]
  unfold valueBasedPayment
  refine Finset.sum_le_sum fun p _ => ?_
  exact div_le_div_of_nonneg_left (hμ p).le hv (le_max_right _ _)
