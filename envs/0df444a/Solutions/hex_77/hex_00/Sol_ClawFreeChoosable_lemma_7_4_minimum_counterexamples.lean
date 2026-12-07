-- Prove2me | solution 1 for ClawFreeChoosable.lemma_7_4_minimum_counterexamples
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:31:51.670034+00:00
-- url     : https://prove2.me/submissions/903122cb-7f7c-4444-bdbe-2557cb584ce3

import Mathlib
import Definitions.hex_c5.hex_a4.Def_ClawFreeChoosable_IsSimplicialClique
import Definitions.hex_16.hex_f1.Def_ClawFreeChoosable_SatisfiesP

set_option autoImplicit false

namespace CF74
open ClawFreeChoosable

theorem restrict_inst {V α : Type} (G : SimpleGraph V) (k : ℕ) (S : Set V) (ϕ : V → α)
    (L : V → Finset α) (h : IsPInstance G k S ϕ L) (Y : Set V) :
    IsPInstance (G.induce Y) k {x | x.1 ∈ S} (fun x => ϕ x.1) (fun x => L x.1) := by
  obtain ⟨⟨hcl, hsimp⟩, hϕ, hL⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    exact hcl hx hy (fun e => hxy (Subtype.ext e))
  · intro s hs x hx y hy hxy
    exact hsimp s.1 hs hx hy (fun e => hxy (Subtype.ext e))
  · intro u hu v hv huv
    exact hϕ u.1 hu v.1 hv huv
  · intro v hv
    exact hL v.1 hv

theorem main (k : ℕ) (𝒞 : ∀ W : Type, SimpleGraph W → Prop)
    (h𝒞 : ∀ (W : Type) (H : SimpleGraph W) (X : Set W), 𝒞 W H → 𝒞 X (H.induce X))
    {V : Type} [Fintype V] (G : SimpleGraph V) {α : Type} (S : Set V) (ϕ : V → α)
    (L : V → Finset α) (hG : 𝒞 V G) (hω : G.cliqueNum ≤ k) (hinst : IsPInstance G k S ϕ L)
    (hunc : ¬ PColorable G S ϕ L)
    (hmin : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (β : Type) (T : Set W) (ψ : W → β)
      (M : W → Finset β), 𝒞 W H → H.cliqueNum ≤ k → IsPInstance H k T ψ M →
        ¬ PColorable H T ψ M → Fintype.card V ≤ Fintype.card W) :
    G.Connected ∧ (∀ v : V, IsSimplicial G v → v ∈ S) ∧
      ∀ X : Set V, X ≠ Set.univ → SatisfiesP (G.induce X) k := by
  classical
  have small : ∀ X : Set V, X ≠ Set.univ → SatisfiesP (G.induce X) k := by
    intro X hX β T ψ M hTM
    by_contra hn
    have h1 := hmin X (G.induce X) β T ψ M (h𝒞 V G X hG)
      ((G.cliqueNum_induce_le X).trans hω) hTM hn
    obtain ⟨v, hv⟩ : ∃ v, v ∉ X := by
      by_contra h
      apply hX
      ext v
      simp only [Set.mem_univ, iff_true]
      by_contra hv
      exact h ⟨v, hv⟩
    have h2 := Finite.card_subtype_lt (p := fun x => x ∈ X) hv
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h2
    have h3 : Fintype.card X = Fintype.card {x // x ∈ X} := Fintype.card_congr (Equiv.refl _)
    omega
  have restrictCol : ∀ X : Set V, X ≠ Set.univ →
      ∃ f : X → α, (∀ u v, (G.induce X).Adj u v → f u ≠ f v) ∧
        (∀ s : X, s.1 ∈ S → f s = ϕ s.1) ∧ ∀ v : X, v.1 ∉ S → f v ∈ L v.1 := by
    intro X hX
    obtain ⟨f, h1, h2, h3⟩ := small X hX α _ _ _ (restrict_inst G k S ϕ L hinst X)
    exact ⟨f, h1, fun s hs => h2 s hs, fun v hv => h3 v hv⟩
  refine ⟨?_, ?_, small⟩
  · -- connected
    have hne : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      exact hunc ⟨fun v => isEmptyElim v, fun u => isEmptyElim u, fun s => isEmptyElim s,
        fun v => isEmptyElim v⟩
    refine ⟨fun u w => ?_⟩
    by_contra hr
    let X : Set V := {x | G.Reachable u x}
    have huX : u ∈ X := SimpleGraph.Reachable.refl u
    have hwX : w ∉ X := hr
    have hX1 : X ≠ Set.univ := fun h => hwX (h ▸ Set.mem_univ w)
    have hX2 : Xᶜ ≠ Set.univ := fun h => (h ▸ Set.mem_univ u : u ∈ Xᶜ) huX
    obtain ⟨f1, p1, s1, l1⟩ := restrictCol X hX1
    obtain ⟨f2, p2, s2, l2⟩ := restrictCol Xᶜ hX2
    apply hunc
    refine ⟨fun v => if h : v ∈ X then f1 ⟨v, h⟩ else f2 ⟨v, h⟩, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
      · simp only [dif_pos ha, dif_pos hb]
        exact p1 ⟨a, ha⟩ ⟨b, hb⟩ hab
      · exact absurd ((show G.Reachable u a from ha).trans hab.reachable) hb
      · exact absurd ((show G.Reachable u b from hb).trans hab.symm.reachable) ha
      · simp only [dif_neg ha, dif_neg hb]
        exact p2 ⟨a, ha⟩ ⟨b, hb⟩ hab
    · intro s hs
      by_cases h : s ∈ X
      · simp only [dif_pos h]; exact s1 ⟨s, h⟩ hs
      · simp only [dif_neg h]; exact s2 ⟨s, h⟩ hs
    · intro v hv
      by_cases h : v ∈ X
      · simp only [dif_pos h]; exact l1 ⟨v, h⟩ hv
      · simp only [dif_neg h]; exact l2 ⟨v, h⟩ hv
  · -- simplicial vertices are in S
    intro v hv
    by_contra hvS
    let X : Set V := {v}ᶜ
    have hX : X ≠ Set.univ := fun h => (h ▸ Set.mem_univ v : v ∈ X) rfl
    obtain ⟨f, p, s, l⟩ := restrictCol X hX
    -- the colours used on N(v)
    let N : Finset V := G.neighborFinset v
    have hNX : ∀ x ∈ N, x ∈ X := fun x hx h => G.loopless.irrefl v
      (by rw [Set.mem_singleton_iff.1 h] at hx; exact (G.mem_neighborFinset _ _).1 hx)
    let used : Finset α := N.attach.image (fun x => f ⟨x.1, hNX x.1 x.2⟩)
    have hcl : G.IsClique (insert v N : Finset V) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (G.mem_neighborFinset _ _).1 hb
      · exact ((G.mem_neighborFinset _ _).1 ha).symm
      · exact hv ((G.mem_neighborFinset _ _).1 ha) ((G.mem_neighborFinset _ _).1 hb) hab
    have hsz : (insert v N).card ≤ k :=
      (SimpleGraph.IsClique.card_le_cliqueNum (G := G) (t := insert v N) (tc := hcl)).trans hω
    have hvN : v ∉ N := fun h => G.loopless.irrefl v ((G.mem_neighborFinset _ _).1 h)
    rw [Finset.card_insert_of_notMem hvN] at hsz
    have hused : used.card ≤ N.card := Finset.card_image_le.trans (by simp)
    have hLv : k ≤ (L v).card := hinst.2.2 v hvS
    obtain ⟨c, hcL, hcu⟩ : ∃ c ∈ L v, c ∉ used := by
      by_contra h
      have : L v ⊆ used := fun c hc => by
        by_contra hcu
        exact h ⟨c, hc, hcu⟩
      have := Finset.card_le_card this
      omega
    apply hunc
    refine ⟨fun u => if h : u = v then c else f ⟨u, h⟩, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a = v <;> by_cases hb : b = v
      · exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
      · simp only [dif_pos ha, dif_neg hb]
        intro he
        apply hcu
        subst ha
        exact Finset.mem_image.2 ⟨⟨b, (G.mem_neighborFinset _ _).2 hab⟩, Finset.mem_attach _ _,
          he.symm⟩
      · simp only [dif_neg ha, dif_pos hb]
        intro he
        apply hcu
        subst hb
        exact Finset.mem_image.2 ⟨⟨a, (G.mem_neighborFinset _ _).2 hab.symm⟩,
          Finset.mem_attach _ _, he⟩
      · simp only [dif_neg ha, dif_neg hb]
        exact p ⟨a, ha⟩ ⟨b, hb⟩ hab
    · intro t ht
      have htv : t ≠ v := fun h => hvS (h ▸ ht)
      simp only [dif_neg htv]
      exact s ⟨t, htv⟩ ht
    · intro u hu
      by_cases huv : u = v
      · simp only [dif_pos huv]; subst huv; exact hcL
      · simp only [dif_neg huv]; exact l ⟨u, huv⟩ hu

end CF74

open ClawFreeChoosable in
theorem solution (k : ℕ) (𝒞 : ∀ W : Type, SimpleGraph W → Prop)
    (h𝒞 : ∀ (W : Type) (H : SimpleGraph W) (X : Set W), 𝒞 W H → 𝒞 X (H.induce X))
    {V : Type} [Fintype V] (G : SimpleGraph V) {α : Type} (S : Set V) (ϕ : V → α)
    (L : V → Finset α) (hG : 𝒞 V G) (hω : G.cliqueNum ≤ k) (hinst : IsPInstance G k S ϕ L)
    (hunc : ¬ PColorable G S ϕ L)
    (hmin : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (β : Type) (T : Set W) (ψ : W → β)
      (M : W → Finset β), 𝒞 W H → H.cliqueNum ≤ k → IsPInstance H k T ψ M →
        ¬ PColorable H T ψ M → Fintype.card V ≤ Fintype.card W) :
    G.Connected ∧ (∀ v : V, IsSimplicial G v → v ∈ S) ∧
      ∀ X : Set V, X ≠ Set.univ → SatisfiesP (G.induce X) k :=
  CF74.main k 𝒞 h𝒞 G S ϕ L hG hω hinst hunc hmin

#print axioms solution
