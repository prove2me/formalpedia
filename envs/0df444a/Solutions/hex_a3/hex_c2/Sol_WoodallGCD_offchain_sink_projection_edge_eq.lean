-- Prove2me | solution 1 for WoodallGCD.offchain_sink_projection_edge_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:53:48.755031+00:00
-- url     : https://prove2.me/submissions/d7c10217-3709-4c41-99f5-5d2432abff38

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (n a : Nat) (y : Nat → Nat)
    (ha : a ≤ n) (hy : ∀ c, c < n → y c = 0 ∨ y c = 1) :
    (∃ c, c < a ∧ y c = 0) ↔ a > leadOnes n y := by
  have key : ∀ m, m ≤ n → (leadOnes m y ≤ m ∧ (∀ c, c < leadOnes m y → y c = 1) ∧
      (leadOnes m y < m → y (leadOnes m y) = 0)) := by
    intro m
    induction m with
    | zero => intro _; simp [leadOnes]
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      simp only [leadOnes]
      by_cases h : leadOnes k y = k ∧ y k = 1
      · rw [if_pos h]
        refine ⟨Nat.le_refl _, ?_, fun hh => absurd hh (Nat.lt_irrefl _)⟩
        intro c hc
        by_cases hck : c = k
        · subst hck; exact h.2
        · rw [h.1] at h2; exact h2 c (by omega)
      · rw [if_neg h]
        refine ⟨by omega, h2, ?_⟩
        intro hlt
        by_cases hl : leadOnes k y < k
        · exact h3 hl
        · have he : leadOnes k y = k := by omega
          rw [he]
          have hyk : y k ≠ 1 := fun e => h ⟨he, e⟩
          rcases hy k (by omega) with e | e
          · exact e
          · exact absurd e hyk
  obtain ⟨h1, h2, h3⟩ := key n (Nat.le_refl _)
  constructor
  · rintro ⟨c, hc, hyc⟩
    by_cases hle : a ≤ leadOnes n y
    · have := h2 c (by omega); omega
    · omega
  · intro hgt
    exact ⟨leadOnes n y, hgt, h3 (by omega)⟩
