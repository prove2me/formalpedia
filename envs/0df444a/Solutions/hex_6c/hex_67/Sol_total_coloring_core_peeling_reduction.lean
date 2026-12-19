-- Prove2me | solution 1 for total_coloring_core_peeling_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:34:00.174675+00:00
-- url     : https://prove2.me/submissions/4fbde047-6581-4d61-a473-5b29580ae438

import Mathlib

open SimpleGraph Finset
open scoped Classical

theorem solution
    (small : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (q : ℕ), Odd q → Fintype.card V ≤ q → q ≤ G.maxDegree + 2 →
      ∃ c : V ⊕ G.edgeSet → Fin q,
        (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
        (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
          c (Sum.inr e) ≠ c (Sum.inr f)) ∧
        (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e)))
    (subcubic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (¬ ∃ q : ℕ, Odd q ∧ Fintype.card V ≤ q ∧ q ≤ G.maxDegree + 2) →
      G.maxDegree ≤ 3 →
      sInf {n | ∃ c : V ⊕ G.edgeSet → Fin n,
        (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
        (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
          c (Sum.inr e) ≠ c (Sum.inr f)) ∧
        (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))} ≤
      G.maxDegree + 2)
    (core : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (¬ ∃ q : ℕ, Odd q ∧ Fintype.card V ≤ q ∧ q ≤ G.maxDegree + 2) →
      4 ≤ G.maxDegree →
      let R : V ⊕ G.edgeSet → V ⊕ G.edgeSet → Prop := fun x y =>
        match x, y with
        | .inl u, .inl v => G.Adj u v
        | .inl v, .inr e => v ∈ e.val
        | .inr e, .inl v => v ∈ e.val
        | .inr e, .inr f => e ≠ f ∧ ∃ v, v ∈ e.val ∧ v ∈ f.val
      ∀ S : Finset (V ⊕ G.edgeSet), S.Nonempty →
        (∀ x ∈ S, G.maxDegree + 2 ≤ (S.filter (R x)).card) →
        ∃ c : V ⊕ G.edgeSet → Fin (G.maxDegree + 2), ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      sInf {n | ∃ c : V ⊕ G.edgeSet → Fin n,
        (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
        (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
          c (Sum.inr e) ≠ c (Sum.inr f)) ∧
        (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))} ≤
      G.maxDegree + 2 := by
  have colourByPeeling : ∀ {α : Type} {R : α → α → Prop} [DecidableRel R] {k : ℕ}
      (hc : ∀ S : Finset α, S.Nonempty → (∀ x ∈ S, k ≤ (S.filter (R x)).card) →
        ∃ c : α → Fin k, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y)
      (_ : ∀ x y, R x y → R y x) (_ : ∀ x, ¬ R x x) (_ : 0 < k)
      (S : Finset α),
      ∃ c : α → Fin k, ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y := by
    intro α R _ k core' symm irr hk S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hS : S.Nonempty
      · by_cases h : ∀ x ∈ S, k ≤ (S.filter (R x)).card
        · exact core' S hS h
        push Not at h
        obtain ⟨x, hx, hlt⟩ := h
        obtain ⟨c, hc⟩ := ih _ (erase_ssubset hx)
        have few : ((S.filter (R x)).image c).card < (univ : Finset (Fin k)).card := by
          rw [card_univ, Fintype.card_fin]
          exact lt_of_le_of_lt card_image_le hlt
        obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card few
        have fresh (y) (hy : y ∈ S) (hr : R x y) : a ≠ c y := fun he =>
          ha (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hr⟩, he.symm⟩)
        refine ⟨Function.update c x a, ?_⟩
        intro u hu v hv huv
        by_cases hux : u = x
        · subst u
          have hvx : v ≠ x := fun e => irr x (e ▸ huv)
          rw [Function.update_self, Function.update_of_ne hvx]
          exact fresh v hv huv
        rw [Function.update_of_ne hux]
        by_cases hvx : v = x
        · subst v
          rw [Function.update_self]
          exact (fresh u hu (symm u x huv)).symm
        rw [Function.update_of_ne hvx]
        exact hc u (mem_erase.mpr ⟨hux, hu⟩) v (mem_erase.mpr ⟨hvx, hv⟩) huv
      · exact ⟨fun _ => ⟨0, hk⟩, fun x hx => (hS ⟨x, hx⟩).elim⟩
  intro V _ _ G _
  by_cases h : ∃ q : ℕ, Odd q ∧ Fintype.card V ≤ q ∧ q ≤ G.maxDegree + 2
  · obtain ⟨q, odd, hv, hq⟩ := h
    exact le_trans (Nat.sInf_le (small G q odd hv hq)) hq
  by_cases hd : G.maxDegree ≤ 3
  · exact subcubic G h hd
  obtain ⟨c, hc⟩ := colourByPeeling (core G h (by omega)) (by
    rintro (u | e) (v | f) huv
    · exact SimpleGraph.Adj.symm huv
    · exact huv
    · exact huv
    · obtain ⟨hne, w, hw, hw'⟩ := huv
      exact ⟨hne.symm, w, hw', hw⟩
  ) (by
    rintro (v | e) hh
    · exact G.loopless.irrefl v hh
    · exact hh.1 rfl
  ) (by omega) univ
  apply Nat.sInf_le
  exact ⟨c, fun u v huv => hc (.inl u) (mem_univ _) (.inl v) (mem_univ _) huv,
    fun e f hne hw => hc (.inr e) (mem_univ _) (.inr f) (mem_univ _) ⟨hne, hw⟩,
    fun v e hv => hc (.inl v) (mem_univ _) (.inr e) (mem_univ _) hv⟩
