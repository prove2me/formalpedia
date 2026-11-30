-- Prove2me | solution 1 for LefebvreVariations.total_coloring_k33
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:04:39.686054+00:00
-- url     : https://prove2.me/submissions/28f6c91e-36a6-4c67-a069-abe1c17eca3a

import Mathlib

def tbl : Fin 6 → Fin 6 → Fin 5 := ![![0, 0, 0, 2, 3, 4], ![0, 0, 0, 3, 4, 2], ![0, 0, 0, 4, 2, 3], ![2, 3, 4, 0, 0, 0], ![3, 4, 2, 0, 0, 0], ![4, 2, 3, 0, 0, 0]]

def eCol : Sym2 (Fin 6) → Fin 5 :=
  Sym2.lift ⟨fun a b => tbl a b, fun a b => by fin_cases a <;> fin_cases b <;> rfl⟩

def vCol : Fin 6 → Fin 5 := ![0, 0, 0, 1, 1, 1]

def adjB (a b : Fin 6) : Prop := (a.val < 3 ∧ 3 ≤ b.val) ∨ (b.val < 3 ∧ 3 ≤ a.val)

instance : DecidableRel adjB := fun a b => by unfold adjB; infer_instance

def isE : Sym2 (Fin 6) → Bool :=
  Sym2.lift ⟨fun a b => decide (adjB a b), fun a b => by fin_cases a <;> fin_cases b <;> rfl⟩

lemma edge_ok : ∀ a b : Sym2 (Fin 6), isE a = true → isE b = true → a ≠ b →
    (∃ v, v ∈ a ∧ v ∈ b) → eCol a ≠ eCol b := by decide

lemma vert_edge_ok : ∀ (v : Fin 6) (a : Sym2 (Fin 6)), isE a = true → v ∈ a → vCol v ≠ eCol a := by
  decide

lemma vert_ok : ∀ v w : Fin 6, adjB v w → vCol v ≠ vCol w := by decide

theorem solution (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hG : ∀ a b : Fin 6, G.Adj a b ↔ (a.val < 3 ∧ 3 ≤ b.val) ∨ (b.val < 3 ∧ 3 ≤ a.val)) :
    ∃ (k : ℕ) (cV : Fin 6 → Fin k) (cE : G.edgeSet → Fin k),
      k ≤ G.maxDegree + 2 ∧
      (∀ v w : Fin 6, G.Adj v w → cV v ≠ cV w) ∧
      (∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ → (∃ v, v ∈ e₁.val ∧ v ∈ e₂.val) → cE e₁ ≠ cE e₂) ∧
      (∀ v : Fin 6, ∀ e : G.edgeSet, v ∈ e.val → cV v ≠ cE e) := by
  have hE : ∀ e : G.edgeSet, isE e.val = true := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | hf a b =>
      rw [SimpleGraph.mem_edgeSet, hG] at he
      simp only [isE, Sym2.lift_mk, decide_eq_true_eq]; exact he
  refine ⟨5, vCol, fun e => eCol e.val, ?_, ?_, ?_, ?_⟩
  · have hnb : G.neighborFinset 0 = {3, 4, 5} := by
      ext w; rw [SimpleGraph.mem_neighborFinset, hG]; fin_cases w <;> simp
    have hdeg : G.degree 0 = 3 := by rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]; rfl
    have := G.degree_le_maxDegree 0
    omega
  · intro v w hvw
    rw [hG] at hvw
    exact vert_ok v w hvw
  · intro e₁ e₂ hne hv
    exact edge_ok e₁.val e₂.val (hE e₁) (hE e₂) (fun h => hne (Subtype.ext h)) hv
  · intro v e hv
    exact vert_edge_ok v e.val (hE e) hv
