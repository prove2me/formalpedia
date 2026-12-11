-- Prove2me | solution 2 for NevoPeevaHallEngine.gapFree_iff_complement_noInducedC4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:59:44.889857+00:00
-- url     : https://prove2.me/submissions/5240a305-b7aa-4361-a6e8-2f9077083ce1

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
open NevoPeevaHallEngine

theorem cadj {n : Nat} (G : SimpleGraph n) (u v : Fin n) :
    (complement G).adj u v = true ↔ u ≠ v ∧ G.adj u v = false := by
  unfold complement
  by_cases h : u = v
  · subst h; simp
  · have : (u == v) = false := beq_false_of_ne h
    simp [this, h]

theorem solution {n : Nat} (G : SimpleGraph n) :
    IsGapFree G ↔ HasNoInducedC4 (complement G) := by
  constructor
  · intro hg a b c d hab hac had hbc hbd hcd e1 e2 e3 e4
    simp only [cadj] at e1 e2 e3 e4 ⊢
    obtain ⟨_, g1⟩ := e1
    obtain ⟨_, g2⟩ := e2
    obtain ⟨_, g3⟩ := e3
    obtain ⟨_, g4⟩ := e4
    by_cases p : G.adj a c = false
    · exact Or.inl ⟨hac, p⟩
    · by_cases q : G.adj b d = false
      · exact Or.inr ⟨hbd, q⟩
      · exfalso
        have p' : G.adj a c = true := by cases h : G.adj a c <;> simp_all
        have q' : G.adj b d = true := by cases h : G.adj b d <;> simp_all
        have := hg a c b d p' q' hab had (Ne.symm hbc) hcd
        have g4' : G.adj a d = false := by rw [G.symm]; exact g4
        have g2' : G.adj c b = false := by rw [G.symm]; exact g2
        rcases this with h | h | h | h <;> simp_all
  · intro hc u1 v1 u2 v2 e1 e2 n1 n2 n3 n4
    have hl : ∀ u : Fin n, ∀ v : Fin n, G.adj u v = true → u ≠ v := by
      intro u v h huv; subst huv; rw [G.loopless] at h; exact absurd h (by simp)
    have h1 := hl _ _ e1
    have h2 := hl _ _ e2
    by_cases hx : G.adj u1 u2 = true ∨ G.adj u1 v2 = true ∨ G.adj v1 u2 = true ∨ G.adj v1 v2 = true
    · exact hx
    · exfalso
      have hx' : G.adj u1 u2 = false ∧ G.adj u1 v2 = false ∧ G.adj v1 u2 = false ∧ G.adj v1 v2 = false := by
        simp only [not_or] at hx
        simp only [Bool.not_eq_true] at hx
        exact hx
      obtain ⟨x1, x2, x3, x4⟩ := hx'
      have x3' : G.adj u2 v1 = false := by rw [G.symm]; exact x3
      have x2' : G.adj v2 u1 = false := by rw [G.symm]; exact x2
      have := hc u1 u2 v1 v2 n1 h1 n2 n3.symm h2 n4
        (by rw [cadj]; exact ⟨n1, x1⟩) (by rw [cadj]; exact ⟨n3.symm, x3'⟩)
        (by rw [cadj]; exact ⟨n4, x4⟩) (by rw [cadj]; exact ⟨n2.symm, x2'⟩)
      rw [cadj, cadj] at this
      rcases this with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all
