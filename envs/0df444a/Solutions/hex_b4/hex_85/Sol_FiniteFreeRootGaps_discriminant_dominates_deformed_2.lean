-- Prove2me | solution 2 for FiniteFreeRootGaps.discriminant_dominates_deformed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:16:38.914867+00:00
-- url     : https://prove2.me/submissions/5ef74494-2c65-441a-bef6-bc22deaf0f6a

import Mathlib
theorem solution (mu U V : Int)
    (hmu : 3 ≤ mu) (hU : mu ≤ U) (hV : mu ≤ V) :
    let Delta := (U * U) * (V * V) + 18 * (U * V) - 4 * (U * U * U + V * V * V) - 27
    let Dmu   := (U * U) * (V * V) + mu * (mu + 3) * (U * V) - (mu + 1) * (U * U * U + V * V * V) - mu * mu * mu
    (mu - 3) * (mu - 3) * (mu - 3) * (mu + 1) ≤ Delta - Dmu := by
  intro Delta Dmu
  simp only [Delta, Dmu]
  obtain ⟨a, rfl⟩ : ∃ a, U = mu + a := ⟨U - mu, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, V = mu + b := ⟨V - mu, by ring⟩
  obtain ⟨c, rfl⟩ : ∃ c, mu = 3 + c := ⟨mu - 3, by ring⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hc : 0 ≤ c := by linarith
  rw [← sub_nonneg]
  ring_nf
  have h1 : 0 ≤ c * (a - b)^2 := by positivity
  have h2 : 0 ≤ c^2 * (a - b)^2 := by positivity
  have h3 : 0 ≤ c * (a^3 + b^3) := by positivity
  have h4 : 0 ≤ c^2 * (a+b) := by positivity
  have h5 : 0 ≤ c^3 * (a+b) := by positivity
  nlinarith [mul_nonneg hc (mul_nonneg ha hb), mul_nonneg (mul_nonneg hc hc) (mul_nonneg ha hb)]
