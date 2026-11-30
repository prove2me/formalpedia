-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_21_pencil_alternatives
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:48.002364+00:00
-- url     : https://prove2.me/submissions/0d199172-2e70-4fc7-b418-155e9fc83257

import Mathlib

set_option autoImplicit false

theorem solution {Y : Type} (A B : Y → ℂ) :
    (∀ s₀ : ℂ, (∀ y, A y - s₀ * B y = 0) → ∀ s y, A y - s * B y = (s₀ - s) * B y) ∧
    (∀ s₁ s₂ s₃ : ℂ, s₁ ≠ s₂ → s₂ ≠ s₃ → s₁ ≠ s₃ →
      (s₂ - s₃ ≠ 0 ∧ s₃ - s₁ ≠ 0 ∧ s₁ - s₂ ≠ 0) ∧
      ∀ y, (s₂ - s₃) * (A y - s₁ * B y) + (s₃ - s₁) * (A y - s₂ * B y) +
        (s₁ - s₂) * (A y - s₃ * B y) = 0) ∧
    ((∃ v : Y → ℂ, ∀ s : ℂ, ∃ c : ℂ, ∀ y, A y - s * B y = c * v y) ∨
      (∀ s t : ℂ, s ≠ t → (∃ y, A y - s * B y ≠ 0) ∧
        ∀ c : ℂ, ∃ y, A y - s * B y ≠ c * (A y - t * B y))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s₀ h s y
    have := h y
    linear_combination this
  · intro s₁ s₂ s₃ h12 h23 h13
    refine ⟨⟨sub_ne_zero.mpr h23, sub_ne_zero.mpr (Ne.symm h13), sub_ne_zero.mpr h12⟩, ?_⟩
    intro y; ring
  · by_cases hB : ∀ y, B y = 0
    · left
      exact ⟨A, fun s => ⟨1, fun y => by rw [hB y]; ring⟩⟩
    push Not at hB
    obtain ⟨y₀, hy₀⟩ := hB
    by_cases hAB : ∃ μ : ℂ, ∀ y, A y = μ * B y
    · left
      obtain ⟨μ, hμ⟩ := hAB
      exact ⟨B, fun s => ⟨μ - s, fun y => by rw [hμ y]; ring⟩⟩
    push Not at hAB
    right
    intro s t hst
    refine ⟨?_, ?_⟩
    · by_contra h
      push Not at h
      obtain ⟨y, hy⟩ := hAB s
      exact hy (by linear_combination h y)
    · intro c
      by_contra h
      push Not at h
      by_cases hc : c = 1
      · subst hc
        have := h y₀
        apply hy₀
        have h2 : (t - s) * B y₀ = 0 := by linear_combination this
        exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hst))
      · obtain ⟨y, hy⟩ := hAB ((s - c * t) / (1 - c))
        apply hy
        have h1c : (1 : ℂ) - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
        field_simp
        linear_combination h y
