-- Prove2me | solution 1 for LefebvreVariations.total_coloring_k4
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:04:38.25656+00:00
-- url     : https://prove2.me/submissions/ec732d4b-1d7a-4807-8b4b-b1094bd2e0c9

import Mathlib

def eCol : Sym2 (Fin 4) → Fin 5 :=
  Sym2.lift ⟨fun a b => ⟨(a.val + b.val) % 5, Nat.mod_lt _ (by norm_num)⟩,
    fun a b => by simp [Nat.add_comm]⟩

def vCol (v : Fin 4) : Fin 5 := ⟨(2 * v.val) % 5, Nat.mod_lt _ (by norm_num)⟩

lemma edge_ok : ∀ a b : Sym2 (Fin 4), ¬ a.IsDiag → ¬ b.IsDiag → a ≠ b →
    (∃ v, v ∈ a ∧ v ∈ b) → eCol a ≠ eCol b := by decide

lemma vert_edge_ok : ∀ (v : Fin 4) (a : Sym2 (Fin 4)), ¬ a.IsDiag → v ∈ a → vCol v ≠ eCol a := by
  decide

theorem solution (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hG : ∀ a b : Fin 4, G.Adj a b ↔ a ≠ b) :
    ∃ (k : ℕ) (cV : Fin 4 → Fin k) (cE : G.edgeSet → Fin k),
      k ≤ G.maxDegree + 2 ∧
      (∀ v w : Fin 4, G.Adj v w → cV v ≠ cV w) ∧
      (∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ → (∃ v, v ∈ e₁.val ∧ v ∈ e₂.val) → cE e₁ ≠ cE e₂) ∧
      (∀ v : Fin 4, ∀ e : G.edgeSet, v ∈ e.val → cV v ≠ cE e) := by
  have hdiag : ∀ e : G.edgeSet, ¬ e.val.IsDiag := fun e => G.not_isDiag_of_mem_edgeSet e.2
  refine ⟨5, vCol, fun e => eCol e.val, ?_, ?_, ?_, ?_⟩
  · have hnb : G.neighborFinset 0 = {1, 2, 3} := by
      ext w; rw [SimpleGraph.mem_neighborFinset, hG]; fin_cases w <;> simp
    have hdeg : G.degree 0 = 3 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]; rfl
    have := G.degree_le_maxDegree 0
    omega
  · intro v w hvw
    rw [hG] at hvw
    revert v w; decide
  · intro e₁ e₂ hne hv
    exact edge_ok e₁.val e₂.val (hdiag e₁) (hdiag e₂) (fun h => hne (Subtype.ext h)) hv
  · intro v e hv
    exact vert_edge_ok v e.val (hdiag e) hv
