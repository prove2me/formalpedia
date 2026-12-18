-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_2_load_exchange
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:18.104262+00:00
-- url     : https://prove2.me/submissions/407424b8-18a6-4502-9297-6757dfb06fc3

import Mathlib

theorem solution (ak bk al bl yk yl uk : ℝ) (hak : 0 ≤ ak) (hal : 0 ≤ al)
    (hmarg : bk + ak * yk < bl + al * yl) (hyk : yk < uk) (hyl : 0 < yl) :
    (∀ ε : ℝ, (ak / 2 * (yk + ε) ^ 2 + bk * (yk + ε)) + (al / 2 * (yl - ε) ^ 2 + bl * (yl - ε)) -
        ((ak / 2 * yk ^ 2 + bk * yk) + (al / 2 * yl ^ 2 + bl * yl)) =
      ε * ((bk + ak * yk) - (bl + al * yl)) + ε ^ 2 * (ak + al) / 2) ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ uk - yk ∧ ε ≤ yl ∧
      (ak / 2 * (yk + ε) ^ 2 + bk * (yk + ε)) + (al / 2 * (yl - ε) ^ 2 + bl * (yl - ε)) <
        (ak / 2 * yk ^ 2 + bk * yk) + (al / 2 * yl ^ 2 + bl * yl) := by
  have hid : ∀ ε : ℝ, (ak / 2 * (yk + ε) ^ 2 + bk * (yk + ε)) + (al / 2 * (yl - ε) ^ 2 + bl * (yl - ε)) -
      ((ak / 2 * yk ^ 2 + bk * yk) + (al / 2 * yl ^ 2 + bl * yl)) =
      ε * ((bk + ak * yk) - (bl + al * yl)) + ε ^ 2 * (ak + al) / 2 := fun ε => by ring
  refine ⟨hid, ?_⟩
  set δ := (bl + al * yl) - (bk + ak * yk) with hδ
  have hδp : 0 < δ := by linarith
  -- choose ε = min (uk - yk) (min yl (δ / (ak + al + 1)))
  set ε := min (uk - yk) (min yl (δ / (ak + al + 1))) with hε
  have hA : 0 < ak + al + 1 := by linarith
  have hεp : 0 < ε := lt_min (by linarith) (lt_min hyl (div_pos hδp hA))
  have hε1 : ε ≤ uk - yk := min_le_left _ _
  have hε2 : ε ≤ yl := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ δ / (ak + al + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hεp, hε1, hε2, ?_⟩
  have key : ε * (ak + al) / 2 < δ := by
    have : ε * (ak + al + 1) ≤ δ := by rwa [le_div_iff₀ hA] at hε3
    nlinarith
  have := hid ε
  have h2 : ε * ((bk + ak * yk) - (bl + al * yl)) + ε ^ 2 * (ak + al) / 2 < 0 := by
    have e : ε * ((bk + ak * yk) - (bl + al * yl)) + ε ^ 2 * (ak + al) / 2 =
        ε * (ε * (ak + al) / 2 - δ) := by rw [hδ]; ring
    rw [e]; exact mul_neg_of_pos_of_neg hεp (by linarith)
  linarith
