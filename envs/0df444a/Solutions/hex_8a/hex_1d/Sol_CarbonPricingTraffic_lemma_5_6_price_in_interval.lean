-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_6_price_in_interval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:39.789779+00:00
-- url     : https://prove2.me/submissions/d53ad005-f2b0-495a-ad1e-2a8652f298af

import Mathlib

theorem solution {X : Type} (WE : ℝ → Set X) (G : X → ℝ) (B llo lhi : ℝ)
    (hlo : ∀ l, 0 ≤ l → ∀ x ∈ WE l, G x ≤ B → llo ≤ l)
    (hhi0 : 0 ≤ lhi) (hhi : ∀ l, 0 ≤ l → ∀ x ∈ WE l, B ≤ G x → l ≤ lhi)
    (l : ℝ) (x : X) (hl : 0 ≤ l) (hx : x ∈ WE l) (hGB : G x ≤ B) (hcs : l * (G x - B) = 0) :
    llo ≤ l ∧ l ≤ lhi := by
  refine ⟨hlo l hl x hx hGB, ?_⟩
  rcases mul_eq_zero.mp hcs with h | h
  · rw [h]; exact hhi0
  · exact hhi l hl x hx (by linarith)
