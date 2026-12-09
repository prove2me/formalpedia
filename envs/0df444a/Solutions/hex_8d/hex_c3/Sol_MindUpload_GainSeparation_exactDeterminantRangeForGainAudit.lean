-- Prove2me | solution 1 for MindUpload.GainSeparation.exactDeterminantRangeForGainAudit
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:59:24.331611+00:00
-- url     : https://prove2.me/submissions/f406d04c-8d36-4fcf-b7e8-0fe70cf207a5

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

theorem solution
    (a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ t : ℝ)
    (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a₁) (hb₀ : 0 ≤ b₀) (hb : b₀ ≤ b₁)
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c₁) (hd₀ : 0 ≤ d₀) (hd : d₀ ≤ d₁) :
    (∃ a b c d : ℝ,
      a₀ ≤ a ∧ a ≤ a₁ ∧ b₀ ≤ b ∧ b ≤ b₁ ∧
      c₀ ≤ c ∧ c ≤ c₁ ∧ d₀ ≤ d ∧ d ≤ d₁ ∧ a*d-b*c = t) ↔
    a₀*d₀-b₁*c₁ ≤ t ∧ t ≤ a₁*d₁-b₀*c₀ := by
  have key : ∀ v0 k t x0 x1 : ℝ, 0 ≤ k → x0 ≤ x1 → v0 ≤ t → t ≤ v0 + k*(x1-x0) →
      ∃ x, x0 ≤ x ∧ x ≤ x1 ∧ v0 + k*(x-x0) = t := by
    intro v0 k t x0 x1 hk hx01 h1 h2
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨x0, le_refl _, ?_, ?_⟩
      · exact hx01
      · simp at h2 ⊢; linarith
    · have hkp : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
      have hkk : k*((t-v0)/k) = t-v0 := mul_div_cancel₀ _ hk0
      refine ⟨x0 + (t-v0)/k, ?_, ?_, ?_⟩
      · nlinarith
      · nlinarith
      · nlinarith
  constructor
  · rintro ⟨a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
    constructor
    · nlinarith [mul_le_mul h1 h7 hd₀ (le_trans ha₀ h1), mul_le_mul h4 h6 (le_trans hc₀ h5) (le_trans hb₀ (le_trans h3 h4))]
    · nlinarith [mul_le_mul h2 h8 (le_trans hd₀ h7) (le_trans ha₀ (le_trans h1 h2)), mul_le_mul h3 h5 hc₀ (le_trans hb₀ h3)]
  · rintro ⟨hl, hu⟩
    have ha1 : 0 ≤ a₁ := le_trans ha₀ ha
    have hc1 : 0 ≤ c₁ := le_trans hc₀ hc
    rcases le_total t (a₁*d₀-b₁*c₁) with s1 | s1
    · obtain ⟨x, hx0, hx1, hx⟩ := key (a₀*d₀-b₁*c₁) d₀ t a₀ a₁ hd₀ ha hl (by linarith)
      exact ⟨x, b₁, c₁, d₀, hx0, hx1, hb, le_refl _, hc, le_refl _, le_refl _, hd, by linarith⟩
    rcases le_total t (a₁*d₁-b₁*c₁) with s2 | s2
    · obtain ⟨x, hx0, hx1, hx⟩ := key (a₁*d₀-b₁*c₁) a₁ t d₀ d₁ ha1 hd s1 (by linarith)
      exact ⟨a₁, b₁, c₁, x, ha, le_refl _, hb, le_refl _, hc, le_refl _, hx0, hx1, by linarith⟩
    rcases le_total t (a₁*d₁-b₀*c₁) with s3 | s3
    · obtain ⟨y, hy0, hy1, hy⟩ := key (a₁*d₁-b₁*c₁) c₁ t 0 (b₁-b₀) hc1 (by linarith) s2 (by linarith)
      exact ⟨a₁, b₁ - y, c₁, d₁, ha, le_refl _, by linarith, by linarith, hc, le_refl _, hd, le_refl _, by linarith⟩
    · obtain ⟨y, hy0, hy1, hy⟩ := key (a₁*d₁-b₀*c₁) b₀ t 0 (c₁-c₀) hb₀ (by linarith) s3 (by linarith)
      exact ⟨a₁, b₀, c₁ - y, d₁, ha, le_refl _, le_refl _, hb, by linarith, by linarith, hd, le_refl _, by linarith⟩


#print axioms solution
