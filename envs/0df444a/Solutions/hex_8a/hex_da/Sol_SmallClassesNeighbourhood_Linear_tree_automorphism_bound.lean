-- Prove2me | solution 1 for SmallClassesNeighbourhood.Linear.tree_automorphism_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:21:11.182565+00:00
-- url     : https://prove2.me/submissions/16f450fc-0599-447f-a13d-a86472b611d3

import Definitions.hex_d5.hex_88.Def_SmallClassesNeighbourhood_Linear_graphBasics
set_option autoImplicit false

namespace SCNTree
open Classical

theorem parent_ex {V : Type} (T : SimpleGraph V) (hc : T.Connected) (r v : V) (hv : v ≠ r) :
    ∃ u, T.Adj u v ∧ T.dist r u < T.dist r v := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist v r
  cases w with
  | nil => exact absurd rfl hv
  | @cons _ u _ h q =>
    refine ⟨u, h.symm, ?_⟩
    have h1 : T.dist u r ≤ q.length := SimpleGraph.dist_le q
    rw [SimpleGraph.Walk.length_cons] at hw
    rw [SimpleGraph.dist_comm, @SimpleGraph.dist_comm _ _ r v]
    omega

theorem bound {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdegree : ∀ v : V, Nat.card (T.neighborSet v) ≤ Δ) :
    Nat.card (T ≃g T) ≤ Fintype.card V * Δ ^ (Fintype.card V - 1) := by
  have hc : T.Connected := hT.connected
  obtain ⟨r⟩ := hc.nonempty
  choose par hpar hlt using parent_ex T hc r
  have hemb : ∀ w : V, Nonempty (T.neighborSet w ↪ Fin Δ) := fun w =>
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact hdegree w)
  let e : ∀ w : V, T.neighborSet w ↪ Fin Δ := fun w => (hemb w).some
  let ι : V → V → Fin Δ := fun w v =>
    if h : v ∈ T.neighborSet w then e w ⟨v, h⟩ else ⟨0, hΔ⟩
  have hι : ∀ w a b, T.Adj w a → T.Adj w b → ι w a = ι w b → a = b := by
    intro w a b ha hb hab
    have ha' : a ∈ T.neighborSet w := ha
    have hb' : b ∈ T.neighborSet w := hb
    simp only [ι, dif_pos ha', dif_pos hb'] at hab
    have := (e w).injective hab
    exact congrArg Subtype.val this
  let F : (T ≃g T) → V × ({v : V // v ≠ r} → Fin Δ) := fun φ =>
    (φ r, fun v => ι (φ (par v.1 v.2)) (φ v.1))
  have hF : Function.Injective F := by
    intro φ ψ hφψ
    simp only [F, Prod.mk.injEq] at hφψ
    obtain ⟨h0, h1⟩ := hφψ
    have key : ∀ n, ∀ v, T.dist r v = n → φ v = ψ v := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro v hv
        by_cases hvr : v = r
        · subst hvr; exact h0
        · have hp : φ (par v hvr) = ψ (par v hvr) :=
            ih _ (hv ▸ hlt v hvr) _ rfl
          have hx := congrFun h1 ⟨v, hvr⟩
          simp only at hx
          rw [hp] at hx
          have a1 : T.Adj (ψ (par v hvr)) (φ v) := by
            rw [← hp]; exact φ.map_rel_iff.2 (hpar v hvr)
          have a2 : T.Adj (ψ (par v hvr)) (ψ v) := ψ.map_rel_iff.2 (hpar v hvr)
          exact hι _ _ _ a1 a2 hx
    ext v
    exact key _ v rfl
  calc Nat.card (T ≃g T) ≤ Nat.card (V × ({v : V // v ≠ r} → Fin Δ)) :=
        Nat.card_le_card_of_injective F hF
    _ = Fintype.card V * Δ ^ (Fintype.card V - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end SCNTree

open SmallClassesNeighbourhood.Linear in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdegree : ∀ v : V, Nat.card (T.neighborSet v) ≤ Δ) :
    Nat.card (T ≃g T) ≤ Fintype.card V * Δ ^ (Fintype.card V - 1) :=
  SCNTree.bound T hT Δ hΔ hdegree

#print axioms solution
