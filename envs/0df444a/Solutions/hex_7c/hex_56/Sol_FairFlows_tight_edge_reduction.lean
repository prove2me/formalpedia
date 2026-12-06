-- Prove2me | solution 1 for FairFlows.tight_edge_reduction
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:23:26.394838+00:00
-- url     : https://prove2.me/submissions/08a9f4ab-0645-4ce7-8871-536197f4960c

import Mathlib
import Definitions.hex_27.hex_b0.Def_FairFlows_Network
import Definitions.hex_63.hex_0a.Def_FairFlows_DecMin


open FairFlows

/-- Inserting the same value into two lists preserves the strict lexicographic order. -/
theorem ff_lex_orderedInsert (k : ℤ) :
    ∀ l₁ l₂ : List ℤ, List.Lex (· < ·) (l₁.orderedInsert (· ≥ ·) k) (l₂.orderedInsert (· ≥ ·) k) ↔
      List.Lex (· < ·) l₁ l₂
  | [], [] => by simp
  | [], b :: t => by
    simp only [List.orderedInsert_nil, List.orderedInsert_cons]
    refine ⟨fun _ => List.Lex.nil, fun _ => ?_⟩
    split_ifs with h
    · exact List.Lex.cons List.Lex.nil
    · exact List.Lex.rel (by omega)
  | a :: t, [] => by
    simp only [List.orderedInsert_nil, List.orderedInsert_cons]
    refine ⟨fun h => ?_, fun h => by cases h⟩
    split_ifs at h with h1
    · rw [List.cons_lex_cons_iff] at h
      rcases h with h | ⟨_, h⟩
      · omega
      · cases h
    · rw [List.cons_lex_cons_iff] at h
      rcases h with h | ⟨h, _⟩ <;> omega
  | a :: t₁, b :: t₂ => by
    simp only [List.orderedInsert_cons]
    have ih := ff_lex_orderedInsert k t₁ t₂
    split_ifs with h1 h2 h2 <;> simp only [List.cons_lex_cons_iff] at * <;> grind

theorem ff_decSorted_erase {A : Type} [DecidableEq A] (F : Finset A) (e : A) (he : e ∈ F)
    (z : A → ℤ) :
    decSorted F z = (decSorted (F.erase e) z).orderedInsert (· ≥ ·) (z e) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · exact Multiset.pairwise_sort _ _
  · exact List.Pairwise.orderedInsert _ _ (Multiset.pairwise_sort _ _)
  · rw [← Multiset.coe_eq_coe]
    rw [Multiset.coe_eq_coe.mpr (List.perm_orderedInsert _ _ _)]
    unfold decSorted
    rw [← Multiset.cons_coe, Multiset.sort_eq, Multiset.sort_eq, Finset.erase_val,
      ← Multiset.map_cons, Multiset.cons_erase he]

theorem ff_val {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ) (e : A)
    (ht : IsTight f g e) (y : A → ℤ) (hy : y ∈ intFlows D f g m) :
    ∃ k : ℤ, f e = (k : WithBot ℤ) ∧ y e = k := by
  obtain ⟨k, hf, hg⟩ := ht
  obtain ⟨_, hb⟩ := hy
  have h1 := (hb e).1 k hf
  have h2 := (hb e).2 k hg
  have h3 : ((y e : ℤ) : ℝ) = k := le_antisymm h2 h1
  exact ⟨k, hf, by exact_mod_cast h3⟩

theorem solution {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (D : Digraph V A) (f : A → WithBot ℤ) (g : A → WithTop ℤ) (m : V → ℤ) (F : Finset A)
    (e : A) (he : e ∈ F) (ht : IsTight f g e) (z : A → ℤ) :
    IsDecMinOn (intFlows D f g m) F z ↔ IsDecMinOn (intFlows D f g m) (F.erase e) z := by
  have key : ∀ y ∈ intFlows D f g m, ∀ x ∈ intFlows D f g m,
      (DecSmaller F y x ↔ DecSmaller (F.erase e) y x) := by
    intro y hy x hx
    obtain ⟨k, hk, hyk⟩ := ff_val D f g m e ht y hy
    obtain ⟨k', hk', hxk⟩ := ff_val D f g m e ht x hx
    have hkk : k' = k := by rw [hk] at hk'; exact (WithBot.coe_injective hk').symm
    unfold DecSmaller
    rw [ff_decSorted_erase F e he y, ff_decSorted_erase F e he x, hyk, hxk, hkk]
    exact ff_lex_orderedInsert k _ _
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun y hy hs => h y hy ((key y hy z hz).mpr hs)⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun y hy hs => h y hy ((key y hy z hz).mp hs)⟩
