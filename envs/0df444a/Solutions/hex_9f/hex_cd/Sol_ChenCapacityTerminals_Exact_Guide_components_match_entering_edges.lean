-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Guide.components_match_entering_edges
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:40:22.920601+00:00
-- url     : https://prove2.me/submissions/8bbeee31-b1e8-4c0a-bd20-00ac4a5f0d39

import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Image
import Mathlib.Tactic

set_option autoImplicit false

open Finset

/-- highest ancestor inside X, following parents while they stay in X -/
def gc_top {V : Type} [DecidableEq V] (par : V → V) (ρ : V) (dep : V → ℕ)
    (hdep : ∀ v, v ≠ ρ → dep (par v) < dep v) (X : Finset V) (v : V) : V :=
  if h : v ≠ ρ ∧ par v ∈ X then gc_top par ρ dep hdep X (par v) else v
termination_by dep v
decreasing_by exact hdep v h.1

theorem solution {V : Type} [DecidableEq V] (par : V → V) (ρ : V) (dep : V → ℕ)
    (hdep : ∀ v, v ≠ ρ → dep (par v) < dep v) (X : Finset V) (hρ : ρ ∉ X) :
    -- adjacency of the undirected guide induced on X
    let adj : V → V → Prop := fun u w => u ∈ X ∧ w ∈ X ∧ (par u = w ∨ par w = u)
    ∃ top : V → V,
      -- every vertex of X has a top in X whose parent lies outside X ...
      (∀ v ∈ X, top v ∈ X ∧ par (top v) ∉ X) ∧
      -- ... two vertices of X are connected in T[X] iff they have the same top ...
      (∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen adj u v ↔ top u = top v) ∧
      -- ... and the tops are exactly the heads of the guide edges entering X, so the components
      -- of T[X] correspond one-to-one to its entering edges
      X.image top = X.filter (fun v => par v ∉ X) := by
  intro adj
  let top := gc_top par ρ dep hdep X
  have htop_eq : ∀ v, top v = if v ≠ ρ ∧ par v ∈ X then top (par v) else v := by
    intro v; show gc_top par ρ dep hdep X v = _; rw [gc_top]; split_ifs <;> rfl
  have hsymm : Symmetric adj := by
    intro u w ⟨hu, hw, h⟩; exact ⟨hw, hu, h.symm⟩
  -- (a) the top lies in X, has its parent outside X, and is reachable inside X
  have ha : ∀ n, ∀ v, dep v = n → v ∈ X →
      top v ∈ X ∧ par (top v) ∉ X ∧ Relation.ReflTransGen adj v (top v) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hn hv
      have hvρ : v ≠ ρ := fun h => hρ (h ▸ hv)
      by_cases hp : par v ∈ X
      · have he : top v = top (par v) := by rw [htop_eq v, if_pos ⟨hvρ, hp⟩]
        obtain ⟨h1, h2, h3⟩ := ih (dep (par v)) (hn ▸ hdep v hvρ) (par v) rfl hp
        rw [he]
        exact ⟨h1, h2, Relation.ReflTransGen.head ⟨hv, hp, Or.inl rfl⟩ h3⟩
      · have he : top v = v := by rw [htop_eq v, if_neg (fun h => hp h.2)]
        rw [he]
        exact ⟨hv, hp, Relation.ReflTransGen.refl⟩
  have ha' : ∀ v ∈ X, top v ∈ X ∧ par (top v) ∉ X ∧ Relation.ReflTransGen adj v (top v) :=
    fun v hv => ha (dep v) v rfl hv
  -- (b) adjacent vertices share the top
  have hb1 : ∀ u w, adj u w → top u = top w := by
    have key : ∀ u, u ∈ X → par u ∈ X → top u = top (par u) := by
      intro u hu hp
      rw [htop_eq u, if_pos ⟨fun h => hρ (h ▸ hu), hp⟩]
    rintro u w ⟨hu, hw, h | h⟩
    · rw [key u hu (h ▸ hw), h]
    · rw [key w hw (h ▸ hu), h]
  have hb : ∀ u v, Relation.ReflTransGen adj u v → top u = top v := by
    intro u v h
    induction h with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (hb1 _ _ hbc)
  refine ⟨top, fun v hv => ⟨(ha' v hv).1, (ha' v hv).2.1⟩, fun u hu v hv => ⟨hb u v, fun h => ?_⟩, ?_⟩
  · have h1 := (ha' u hu).2.2
    have h2 := (ha' v hv).2.2
    rw [h] at h1
    have hrev : ∀ a b, Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hsymm hbc) ih
    exact h1.trans (hrev _ _ h2)
  · ext w
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(ha' v hv).1, (ha' v hv).2.1⟩
    · rintro ⟨hw, hp⟩
      refine ⟨w, hw, ?_⟩
      rw [htop_eq w, if_neg (fun h => hp h.2)]
