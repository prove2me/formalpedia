-- Prove2me | solution 1 for SutterCapApprox.claim_G_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:24:06.965468+00:00
-- url     : https://prove2.me/submissions/15a674ae-f82b-4edf-b18b-96a23446e230

import Mathlib

theorem solution (A B ξ1 ξ2 Ahat Bhat : ℝ) (hA : 0 ≤ A ∨ ξ2 = 0) (hξ1 : 0 ≤ ξ1) (hξ2 : 0 ≤ ξ2)
    (hB : ξ2 < B) (hAhat : A - ξ1 ≤ Ahat ∧ Ahat ≤ A + ξ1)
    (hBhat : B - ξ2 ≤ Bhat ∧ Bhat ≤ B + ξ2) :
    |A / B - Ahat / Bhat| ≤ max (A / B - (A - ξ1) / (B + ξ2)) ((A + ξ1) / (B - ξ2) - A / B) := by
  obtain ⟨hA1, hA2⟩ := hAhat
  obtain ⟨hB1, hB2⟩ := hBhat
  have hB0 : 0 < B := by linarith
  have hm : 0 < B - ξ2 := by linarith
  have hp : 0 < B + ξ2 := by linarith
  have hBh : 0 < Bhat := by linarith
  rw [abs_le]
  constructor
  · -- lower: Ahat/Bhat - A/B ≤ M
    have h1 : Ahat / Bhat ≤ (A + ξ1) / (B - ξ2) := by
      rcases hA with hA | h0
      · calc Ahat / Bhat ≤ (A + ξ1) / Bhat := div_le_div_of_nonneg_right hA2 hBh.le
          _ ≤ (A + ξ1) / (B - ξ2) := div_le_div_of_nonneg_left (by linarith) hm hB1
      · subst h0
        have : Bhat = B := by linarith
        subst this
        simp only [sub_zero]
        exact div_le_div_of_nonneg_right hA2 hBh.le
    have := le_max_right (A / B - (A - ξ1) / (B + ξ2)) ((A + ξ1) / (B - ξ2) - A / B)
    linarith
  · have h2 : A / B - Ahat / Bhat ≤ max (A / B - (A - ξ1) / (B + ξ2)) ((A + ξ1) / (B - ξ2) - A / B) := by
      rcases hA with hA | h0
      · by_cases hAh : 0 ≤ Ahat
        · have : (A - ξ1) / (B + ξ2) ≤ Ahat / Bhat := by
            by_cases hc : 0 ≤ A - ξ1
            · calc (A - ξ1) / (B + ξ2) ≤ (A - ξ1) / Bhat := div_le_div_of_nonneg_left hc hBh hB2
                _ ≤ Ahat / Bhat := div_le_div_of_nonneg_right hA1 hBh.le
            · push_neg at hc
              have : (A - ξ1) / (B + ξ2) < 0 := div_neg_of_neg_of_pos hc hp
              have : 0 ≤ Ahat / Bhat := div_nonneg hAh hBh.le
              linarith
          have := le_max_left (A / B - (A - ξ1) / (B + ξ2)) ((A + ξ1) / (B - ξ2) - A / B)
          linarith
        · push_neg at hAh
          have e1 : Ahat / (B - ξ2) ≤ Ahat / Bhat := by
            rw [div_le_div_iff₀ hm hBh]; nlinarith
          have e2 : (A - ξ1) / (B - ξ2) ≤ Ahat / (B - ξ2) := div_le_div_of_nonneg_right hA1 hm.le
          have e3 : A / B - (A - ξ1) / (B - ξ2) ≤ (A + ξ1) / (B - ξ2) - A / B := by
            have : 2 * (A / B) ≤ 2 * (A / (B - ξ2)) := by
              have := div_le_div_of_nonneg_left hA hm (by linarith : B - ξ2 ≤ B)
              linarith
            have h3 : (A + ξ1) / (B - ξ2) + (A - ξ1) / (B - ξ2) = 2 * (A / (B - ξ2)) := by ring
            linarith
          have := le_max_right (A / B - (A - ξ1) / (B + ξ2)) ((A + ξ1) / (B - ξ2) - A / B)
          linarith
      · subst h0
        have : Bhat = B := by linarith
        subst this
        simp only [sub_zero, add_zero]
        have : (A - ξ1) / Bhat ≤ Ahat / Bhat := div_le_div_of_nonneg_right hA1 hBh.le
        have := le_max_left (A / Bhat - (A - ξ1) / Bhat) ((A + ξ1) / Bhat - A / Bhat)
        linarith
    linarith
