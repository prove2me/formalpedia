-- Prove2me | solution 1 for MCPoise.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:29:37.984088+00:00
-- url     : https://prove2.me/submissions/dbc3f848-4509-4ae9-b9f6-fddae927fad3

import Mathlib
import Definitions.hex_14.hex_e0.Def_MCPoise_IsPathIn

open MCPoise

theorem MCPoise_walk_of_list {V : Type*} (H : SimpleGraph V) (p : List V) :
    ∀ a b, p.head? = some a → p.getLast? = some b → (∀ x ∈ pEdges p, x ∈ H.edgeSet) →
      ∃ w : H.Walk a b, w.length = (pEdges p).length := by
  induction p with
  | nil => intro a b h; simp at h
  | cons x rest ih =>
    intro a b ha hb hE
    cases rest with
    | nil =>
      simp at ha hb
      subst ha; subst hb
      exact ⟨SimpleGraph.Walk.nil, by simp [pEdges]⟩
    | cons y rest =>
      simp at ha
      subst ha
      have hxy : H.Adj x y := by
        have := hE s(x, y) (by simp [pEdges])
        simpa using this
      have hb' : (y :: rest).getLast? = some b := by
        rw [List.getLast?_cons_cons] at hb; exact hb
      obtain ⟨w, hw⟩ := ih y b (by simp) hb' (fun e he => hE e (by
        simp [pEdges] at he ⊢; right; exact he))
      exact ⟨SimpleGraph.Walk.cons hxy w, by simp [pEdges] at hw ⊢; exact hw⟩

open scoped Classical in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) (r : V)
    (S S' : Finset V) (Lp : ℕ) (hS' : S' ⊆ S) (hcount : S.card ≤ 3 * S'.card)
    (P : V → List V) (e : V → V)
    (hP : ∀ t ∈ S', IsPathIn G t (e t) (P t) ∧ e t ∈ insert r S ∧ e t ≠ t ∧
      (pEdges (P t)).length ≤ 4 * Lp)
    (hH : ∀ t ∈ S', ∀ x ∈ pEdges (P t), x ∈ H.edgeSet)
    (F F' : SimpleGraph V) (hF : ∀ u v, F.Adj u v ↔ u ≠ v ∧ ∃ t ∈ S', s(u, v) = s(t, e t))
    (hle : F' ≤ F) (hac : F'.IsAcyclic) (hspan : ∀ u v, F.Reachable u v → F'.Reachable u v)
    (c : V → Bool) (hc : ∀ u v, F'.Adj u v → c u ≠ c v) (b : Bool)
    (hb : (S'.filter fun t => c t = !b).card ≤ (S'.filter fun t => c t = b).card) :
    6 * (S \ S'.filter fun t => c t = b).card ≤ 5 * S.card ∧
      ∀ t ∈ S'.filter fun t => c t = b,
        ∃ u, (u ∈ S \ S'.filter (fun t => c t = b) ∨ u = r) ∧
          ∃ w : H.Walk t u, w.length ≤ 4 * Lp := by
  constructor
  · have hsub : S'.filter (fun t => c t = b) ⊆ S := (Finset.filter_subset _ _).trans hS'
    have h1 := Finset.card_sdiff_add_card_eq_card hsub
    have h2 := Finset.card_filter_add_card_filter_not (s := S') (fun t => c t = b)
    have h3 : S'.filter (fun t => ¬ c t = b) = S'.filter (fun t => c t = !b) := by
      apply Finset.filter_congr
      intro t _
      cases c t <;> cases b <;> simp
    rw [h3] at h2
    omega
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨htS, htb⟩ := ht
    obtain ⟨-, -, hne, -⟩ := hP t htS
    have hFadj : F.Adj t (e t) := (hF t (e t)).2 ⟨fun h => hne h.symm, t, htS, rfl⟩
    have hex : ∃ u, F'.Adj t u := by
      obtain ⟨w⟩ := hspan t (e t) hFadj.reachable
      have hne' : t ≠ e t := fun h => hne h.symm
      revert hne'
      generalize e t = v at w
      intro hne'
      cases w with
      | nil => exact absurd rfl hne'
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨u, hadj⟩ := hex
    have hcu : c u ≠ b := fun h => hc t u hadj (htb.trans h.symm)
    obtain ⟨-, t', ht', hs⟩ := (hF t u).1 (hle hadj)
    obtain ⟨hpath, hmem, -, hlen⟩ := hP t' ht'
    have huR : u ∉ S'.filter (fun t => c t = b) := fun h => hcu (Finset.mem_filter.1 h).2
    obtain ⟨w, hw⟩ := MCPoise_walk_of_list H (P t') t' (e t') hpath.2.2.1 hpath.2.2.2 (hH t' ht')
    rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2
      refine ⟨e t, ?_, w, by omega⟩
      rcases Finset.mem_insert.1 hmem with h | h
      · exact Or.inr h
      · exact Or.inl (Finset.mem_sdiff.2 ⟨h, huR⟩)
    · subst h1; subst h2
      refine ⟨u, Or.inl (Finset.mem_sdiff.2 ⟨hS' ht', huR⟩), w.reverse, by simp; omega⟩
