-- Prove2me | solution 1 for ChoresWMMS.capped_price_le_scaled_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:09:13.306483+00:00
-- url     : https://prove2.me/submissions/88aac0e0-932c-41d0-bd41-5eadd657a4a1

import Mathlib

theorem solution (ρ u wa lama cah ph : ℝ) (hu : 0 < u) (hlam : lama ≤ u)
    (hc : 0 ≤ cah) (hdual : cah ≤ ρ * wa → ph ≤ lama * cah) :
    min ph (ρ * u * wa) ≤ u * cah := by
  by_cases he : cah ≤ ρ * wa
  · have h1 := hdual he
    have h2 : lama * cah ≤ u * cah := mul_le_mul_of_nonneg_right hlam hc
    exact le_trans (min_le_left _ _) (by linarith)
  · push Not at he
    have : ρ * u * wa ≤ u * cah := by nlinarith
    exact le_trans (min_le_right _ _) this
