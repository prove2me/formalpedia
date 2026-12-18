-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_3_3_price_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:52:17.727912+00:00
-- url     : https://prove2.me/submissions/5717f2f3-667b-4dd3-9c61-f96d19328d4d

import Mathlib

theorem solution {J : Type} [Fintype J] (lam α β B B' G Gy M : J → ℝ) (D : ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hα : ∀ j, 0 < α j) (hβ : ∀ j, β j ≤ 1)
    (hB' : ∀ j, (1 - β j) * B' j = α j * B j) (hδ : ∀ j, Gy j < B j)
    (h5 : ∀ j, 0 ≤ lam j * (G j - B' j))
    (hD : ∑ j, lam j * ((1 - β j) * G j - α j * Gy j) ≤ D) :
    (∑ j, lam j * ((1 - β j) * G j - α j * Gy j) =
        ∑ j, lam j * (1 - β j) * (G j - B' j) + ∑ j, lam j * α j * (B j - Gy j)) ∧
    (∀ j, lam j ≤ D / (α j * (B j - Gy j))) ∧
    ((∀ j, D / (α j * (B j - Gy j)) < M j) → (∀ j, B' j < G j → lam j = M j) →
      ∀ j, G j ≤ B' j) := by
  have hid : ∑ j, lam j * ((1 - β j) * G j - α j * Gy j) =
      ∑ j, lam j * (1 - β j) * (G j - B' j) + ∑ j, lam j * α j * (B j - Gy j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hB' j
    linear_combination (lam j) * this
  have hA : ∀ j, 0 ≤ lam j * (1 - β j) * (G j - B' j) := fun j => by
    have := mul_nonneg (sub_nonneg.mpr (hβ j)) (h5 j)
    linarith [show lam j * (1 - β j) * (G j - B' j) = (1 - β j) * (lam j * (G j - B' j)) by ring]
  have hBn : ∀ j, 0 ≤ lam j * α j * (B j - Gy j) := fun j =>
    mul_nonneg (mul_nonneg (hlam j) (hα j).le) (sub_nonneg.mpr (hδ j).le)
  have hbound : ∀ j, lam j ≤ D / (α j * (B j - Gy j)) := by
    intro j
    have hpos : 0 < α j * (B j - Gy j) := mul_pos (hα j) (sub_pos.mpr (hδ j))
    rw [le_div_iff₀ hpos]
    have h1 : 0 ≤ ∑ j, lam j * (1 - β j) * (G j - B' j) := Finset.sum_nonneg fun j _ => hA j
    have h2 : lam j * α j * (B j - Gy j) ≤ ∑ j, lam j * α j * (B j - Gy j) :=
      Finset.single_le_sum (fun j _ => hBn j) (Finset.mem_univ j)
    nlinarith [hid, hD, h1, h2]
  refine ⟨hid, hbound, fun hM hsat j => ?_⟩
  by_contra hc
  push Not at hc
  have := hsat j hc
  linarith [hbound j, hM j]
