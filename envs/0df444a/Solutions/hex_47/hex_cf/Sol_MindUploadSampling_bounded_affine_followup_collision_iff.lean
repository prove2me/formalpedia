-- Prove2me | solution 1 for MindUploadSampling.bounded_affine_followup_collision_iff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T09:16:07.110155+00:00
-- url     : https://prove2.me/submissions/6f290d1a-65f1-441d-b7a4-8193d10a2f80

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
theorem solution
    (N : Nat) (a₁ b₁ a₂ b₂ : ℝ)
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (ho : a₁ ≤ a₂)
    (s f ε : Fin N → ℝ) (hs : ∀ i, 0 ≤ s i) (hε : ∀ i, 0 ≤ ε i) :
    (∃ (x₁ x₂ : ℝ) (y : Fin N → ℝ),
      (a₁ ≤ x₁ ∧ x₁ ≤ b₁) ∧ (a₂ ≤ x₂ ∧ x₂ ≤ b₂) ∧
      ∀ i, |y i - (f i + s i * x₁)| ≤ ε i ∧ |y i - (f i + s i * x₂)| ≤ ε i) ↔
    ∀ i, s i * (a₂ - b₁) ≤ 2 * ε i := by
  constructor
  · rintro ⟨x₁, x₂, y, ⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩, h⟩ i
    obtain ⟨h1, h2⟩ := h i
    rw [abs_le] at h1 h2
    have hsi := hs i
    have hd : a₂ - b₁ ≤ x₂ - x₁ := by linarith
    have : s i * (a₂ - b₁) ≤ s i * (x₂ - x₁) := mul_le_mul_of_nonneg_left hd hsi
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  · intro h
    by_cases hc : a₂ ≤ b₁
    · refine ⟨a₂, a₂, fun i => f i + s i * a₂, ⟨ho, hc⟩, ⟨le_rfl, h₂⟩, fun i => ?_⟩
      simp only [sub_self, abs_zero]
      exact ⟨hε i, hε i⟩
    · replace hc := lt_of_not_ge hc
      refine ⟨b₁, a₂, fun i => f i + s i * ((b₁ + a₂) / 2), ⟨h₁, le_rfl⟩, ⟨le_rfl, h₂⟩, fun i => ?_⟩
      have hi := h i
      have hsi := hs i
      have hεi := hε i
      constructor
      · rw [abs_le]; constructor <;> nlinarith
      · rw [abs_le]; constructor <;> nlinarith
