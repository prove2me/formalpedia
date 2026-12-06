-- Prove2me | solution 1 for AlgoTransparency.eq_14_case9
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:47:09.815499+00:00
-- url     : https://prove2.me/submissions/706a4c34-8092-4127-ad9c-e5461ec51c95

import Mathlib
import Definitions.hex_94.hex_4f.Def_AlgoTransparency_Standing
import Definitions.hex_ef.hex_ef.Def_AlgoTransparency_beta2

open AlgoTransparency in
theorem solution (p : Params) (hp : Standing p) :
    0 < p.R * (2 * p.lam - 1) * (p.α + p.β - p.R) - p.α * p.β * p.lam ^ 2 ∧
    ((p.R - p.β) * (2 * p.lam - 1) * (p.α + p.β - p.R) *
          (p.lam * p.θ * (p.α - p.R) - (1 - p.θ) * (1 - p.lam) * p.R) /
        (p.R * (2 * p.lam - 1) * (p.α + p.β - p.R) - p.α * p.β * p.lam ^ 2) <
        p.θ * (p.α + p.β) + (1 - p.θ) * p.β - p.R ↔
      beta2 p < p.β) := by
  obtain ⟨θ, l, R, a, b⟩ := p
  obtain ⟨⟨ht0, ht1⟩, ⟨hl0, hl1⟩, ⟨hb0, hbR, hRa⟩, ⟨hA1, hA2⟩, ⟨hB1, hB2⟩⟩ := hp
  simp only at *
  have hs : 0 < θ * (1 - l) + (1 - θ) * l := by nlinarith
  have htl : 0 < θ * l := by nlinarith
  rw [div_lt_iff₀ htl] at hA1
  rw [lt_div_iff₀ ht0] at hA2
  have hF2 : 0 < (R - b) * (θ * (1 - l) + (1 - θ) * l) - a * θ * (1 - l) := by
    have : θ * (1 - l) * a / (θ * (1 - l) + (1 - θ) * l) < R - b := by linarith
    rw [div_lt_iff₀ hs] at this
    nlinarith
  have hden : 0 < (a - R) * l + R * (1 - l) := by nlinarith
  have hD : 0 < R * (2 * l - 1) * (a + b - R) - a * b * l ^ 2 := by
    rcases le_or_gt 0 (R * (2 * l - 1) - a * l ^ 2) with hc | hc
    · have h1 : 0 < R * (2 * l - 1) := by nlinarith [sq_nonneg l]
      nlinarith [mul_pos h1 (sub_pos.2 hRa), mul_nonneg hb0.le hc]
    · have hG : 0 ≤ a * l * (1 - l) * (a * (θ * l) - (θ * l + (1 - θ) * (1 - l)) * R) := by
        have : 0 ≤ a * l * (1 - l) := by
          apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        exact mul_nonneg this (by linarith)
      have e : (R * (2 * l - 1) * (a + b - R) - a * b * l ^ 2) * (θ * (1 - l) + (1 - θ) * l)
          = ((R - b) * (θ * (1 - l) + (1 - θ) * l) - a * θ * (1 - l)) * (a * l ^ 2 - R * (2 * l - 1))
            + a * l * (1 - l) * (a * (θ * l) - (θ * l + (1 - θ) * (1 - l)) * R) := by ring
      have : 0 < (R * (2 * l - 1) * (a + b - R) - a * b * l ^ 2) * (θ * (1 - l) + (1 - θ) * l) := by
        rw [e]; nlinarith [mul_pos hF2 (neg_pos.2 hc)]
      exact pos_of_mul_pos_left this hs.le
  refine ⟨hD, ?_⟩
  have hb2 : ((a - R) * l + R * (1 - l)) * (b - beta2 ⟨θ, l, R, a, b⟩)
      = b * ((a - R) * l + R * (1 - l)) - (R * ((a - R) * l + R * (1 - l)) - a * R * (1 - l)) := by
    unfold beta2; simp only
    field_simp
  have key : (θ * (a + b) + (1 - θ) * b - R) * (R * (2 * l - 1) * (a + b - R) - a * b * l ^ 2)
      - (R - b) * (2 * l - 1) * (a + b - R) * (l * θ * (a - R) - (1 - θ) * (1 - l) * R)
      = ((a - R) * l + R * (1 - l)) * (b - beta2 ⟨θ, l, R, a, b⟩)
        * ((R - b) * (θ * (1 - l) + (1 - θ) * l) - a * θ * (1 - l)) := by
    rw [hb2]; ring
  rw [div_lt_iff₀ hD, ← sub_pos, key, mul_pos_iff_of_pos_right hF2,
    mul_pos_iff_of_pos_left hden, sub_pos]
