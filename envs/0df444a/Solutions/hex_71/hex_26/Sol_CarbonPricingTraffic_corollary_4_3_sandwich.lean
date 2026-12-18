-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:33.433492+00:00
-- url     : https://prove2.me/submissions/c975aded-186e-4903-beb8-0531a0e64892

import Mathlib

theorem solution {κs : Type} (K : Finset κs) (deg : κs → ℝ) (d : ℝ)
    (Ψk Gk : κs → ℝ) (hdeg : ∀ κ ∈ K, 0 ≤ deg κ ∧ deg κ ≤ d) (hΨ : ∀ κ ∈ K, 0 ≤ Ψk κ)
    (heuler : ∀ κ ∈ K, Gk κ = (deg κ + 1) * Ψk κ) :
    ∑ κ ∈ K, Ψk κ ≤ ∑ κ ∈ K, Gk κ ∧ ∑ κ ∈ K, Gk κ ≤ (d + 1) * ∑ κ ∈ K, Ψk κ ∧
    ∀ B'' : ℝ, ∑ κ ∈ K, Gk κ < B'' / (d + 1) → 0 ≤ d → (d + 1) * ∑ κ ∈ K, Ψk κ < B'' := by
  have h1 : ∑ κ ∈ K, Ψk κ ≤ ∑ κ ∈ K, Gk κ := Finset.sum_le_sum fun κ hκ => by
    rw [heuler κ hκ]; nlinarith [hΨ κ hκ, (hdeg κ hκ).1]
  have h2 : ∑ κ ∈ K, Gk κ ≤ (d + 1) * ∑ κ ∈ K, Ψk κ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun κ hκ => by
      rw [heuler κ hκ]
      exact mul_le_mul_of_nonneg_right (by linarith [(hdeg κ hκ).2]) (hΨ κ hκ)
  refine ⟨h1, h2, fun B'' hB hd => ?_⟩
  have hd1 : 0 < d + 1 := by linarith
  have := mul_lt_mul_of_pos_left (lt_of_le_of_lt h1 hB) hd1
  rwa [mul_div_cancel₀ _ hd1.ne'] at this
