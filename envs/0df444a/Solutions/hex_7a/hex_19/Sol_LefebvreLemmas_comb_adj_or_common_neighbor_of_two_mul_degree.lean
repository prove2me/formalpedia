-- Prove2me | solution 1 for LefebvreLemmas.comb_adj_or_common_neighbor_of_two_mul_degree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:48:53.936678+00:00
-- url     : https://prove2.me/submissions/8bd9c79d-6702-4ec9-b8f9-12a517f068f9

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, n ≤ 2 * G.degree v + 1) (u w : Fin n) (huw : u ≠ w) :
    G.Adj u w ∨ ∃ x, G.Adj u x ∧ G.Adj x w := by
  classical
  by_cases ha : G.Adj u w
  · exact Or.inl ha
  right
  by_contra h
  push_neg at h
  have hd : Disjoint (G.neighborFinset u) (G.neighborFinset w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact h x ((G.mem_neighborFinset u x).mp hx) ((G.mem_neighborFinset w x).mp hy).symm
  have hs : G.neighborFinset u ∪ G.neighborFinset w ⊆ (Finset.univ.erase u).erase w := by
    intro x hx
    rw [Finset.mem_union] at hx
    simp only [SimpleGraph.mem_neighborFinset] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro rfl
      exact hx.elim ha (G.loopless.irrefl _)
    · rintro rfl
      exact hx.elim (G.loopless.irrefl _) (fun h => ha h.symm)
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem (by simp [huw.symm]), Finset.card_erase_of_mem (Finset.mem_univ u)] at hc
  simp only [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_univ, Fintype.card_fin] at hc
  have htwo : 2 ≤ n := by have h₁ := u.isLt; have h₂ := w.isLt; have h₃ : u.val ≠ w.val := fun he => huw (Fin.ext he); omega
  have h₁ := hdeg u
  have h₂ := hdeg w
  omega
