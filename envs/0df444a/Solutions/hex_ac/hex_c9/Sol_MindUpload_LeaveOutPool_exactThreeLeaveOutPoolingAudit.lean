-- Prove2me | solution 1 for MindUpload.LeaveOutPool.exactThreeLeaveOutPoolingAudit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T13:37:39.552494+00:00
-- url     : https://prove2.me/submissions/a79c6103-ce65-4aee-8954-12667ea71421

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
theorem solution
    (S l₁ u₁ l₂ u₂ l₃ u₃ : ℝ)
    (h₁ : l₁ ≤ u₁) (h₂ : l₂ ≤ u₂) (h₃ : l₃ ≤ u₃) :
    (∃ x y z : ℝ, x+y+z=S ∧
      l₁ ≤ y+z ∧ y+z ≤ u₁ ∧ l₂ ≤ x+z ∧ x+z ≤ u₂ ∧
      l₃ ≤ x+y ∧ x+y ≤ u₃) ↔
    l₁+l₂+l₃ ≤ 2*S ∧ 2*S ≤ u₁+u₂+u₃ := by
  constructor
  · rintro ⟨x, y, z, h, a1, a2, b1, b2, c1, c2⟩
    constructor <;> linarith
  · rintro ⟨hl, hu⟩
    obtain ⟨a, b, c, ha1, ha2, hb1, hb2, hc1, hc2, hs⟩ :
        ∃ a b c : ℝ, l₁ ≤ a ∧ a ≤ u₁ ∧ l₂ ≤ b ∧ b ≤ u₂ ∧ l₃ ≤ c ∧ c ≤ u₃ ∧ a+b+c = 2*S := by
      by_cases p : 2*S - (l₁+l₂+l₃) ≤ u₁ - l₁
      · exact ⟨l₁ + (2*S - (l₁+l₂+l₃)), l₂, l₃, by linarith, by linarith, le_rfl, h₂, le_rfl, h₃, by linarith⟩
      · by_cases q : 2*S - (l₁+l₂+l₃) ≤ (u₁ - l₁) + (u₂ - l₂)
        · exact ⟨u₁, l₂ + (2*S - (l₁+l₂+l₃) - (u₁ - l₁)), l₃, h₁, le_rfl, by linarith, by linarith, le_rfl, h₃, by linarith⟩
        · exact ⟨u₁, u₂, l₃ + (2*S - (l₁+l₂+l₃) - (u₁ - l₁) - (u₂-l₂)), h₁, le_rfl, h₂, le_rfl, by linarith, by linarith, by linarith⟩
    exact ⟨S - a, S - b, S - c, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
