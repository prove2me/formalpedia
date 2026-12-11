-- Prove2me | solution 1 for Dangalchev2026.thm4
-- status  : ACCEPTED   (prove)
-- author  : @koehnef
-- created : 2026-12-11T11:49:11.689486+00:00
-- url     : https://prove2.me/submissions/d5d1631b-df4f-4669-be53-aac8c5150337

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_1c.hex_5d.Thm_Dangalchev2026_thm3
import Mathlib

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

variable {n : ℕ}

abbrev K (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) := compPrism (⊤ : SimpleGraph (Fin n))

lemma K_adj_inl_inl {i j : Fin n} (h : i ≠ j) : (K n).Adj (Sum.inl i) (Sum.inl j) := by
  simp [K, compPrism, prismAdj, h]

lemma K_adj_inl_inr {i j : Fin n} : (K n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  simp [K, compPrism, prismAdj]

lemma K_adj_inr_inl {i j : Fin n} : (K n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := by
  simp [K, compPrism, prismAdj]

lemma K_not_adj_inr_inr {i j : Fin n} : ¬ (K n).Adj (Sum.inr i) (Sum.inr j) := by
  simp [K, compPrism, prismAdj]

lemma weight_zero : weight (0 : ℕ∞) = 1 := by norm_num [weight]
lemma weight_one : weight 1 = (1/2 : ℚ) := by norm_num [weight]
lemma weight_two : weight 2 = (1/4 : ℚ) := by norm_num [weight]
lemma weight_three : weight 3 = (1/8 : ℚ) := by norm_num [weight]

lemma edist_le_two {W : Type*} {H : SimpleGraph W} {x y z : W} (h1 : H.Adj x y) (h2 : H.Adj y z) :
    H.edist x z ≤ 2 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 .nil))).trans (by simp)

lemma edist_le_three {W : Type*} {H : SimpleGraph W} {x y z w : W}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) : H.edist x w ≤ 3 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))).trans (by simp)

lemma two_le_edist {W : Type*} {H : SimpleGraph W} {x y : W} (hne : x ≠ y) (hadj : ¬ H.Adj x y) :
    2 ≤ H.edist x y := by
  by_contra h
  rw [not_le] at h
  lift H.edist x y to ℕ using h.ne_top with k hk
  have : k < 2 := by exact_mod_cast h
  interval_cases k
  · exact hne (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact hadj (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm)

/-- The graph `K n` with the extra edge between `inl a` and `inr b`. -/
abbrev H (n : ℕ) (a b : Fin n) : SimpleGraph (Fin n ⊕ Fin n) :=
  K n ⊔ fromEdgeSet {s(Sum.inl a, Sum.inr b)}

lemma H_adj {a b : Fin n} (hab : a ≠ b) (x y : Fin n ⊕ Fin n) :
    (H n a b).Adj x y ↔ (K n).Adj x y ∨ (x = Sum.inl a ∧ y = Sum.inr b) ∨
      (x = Sum.inr b ∧ y = Sum.inl a) := by
  rw [H, sup_adj, fromEdgeSet_adj]
  constructor
  · rintro (h | ⟨hmem, hne⟩)
    · exact Or.inl h
    · simp only [Set.mem_singleton_iff] at hmem
      rw [Sym2.eq_iff] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by simp, by simp [hab]⟩
    · exact Or.inr ⟨by simp [Sym2.eq_swap], by simp [hab]⟩

/-- The neighbours of `inr i` in `H n a b`. -/
lemma H_neighbors_inr {a b : Fin n} (hab : a ≠ b) (i : Fin n) (w : Fin n ⊕ Fin n) :
    (H n a b).Adj (Sum.inr i) w ↔ w = Sum.inl i ∨ (i = b ∧ w = Sum.inl a) := by
  rw [H_adj hab]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · cases w with
      | inl k => rw [K_adj_inr_inl] at h; exact Or.inl (by simp [h])
      | inr k => exact absurd h K_not_adj_inr_inr
    · exact absurd h1 (by simp)
    · exact Or.inr ⟨by simpa using h1, h2⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · exact Or.inl ((K_adj_inr_inl (i := i) (j := i)).2 rfl)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

lemma H_edist_inl_inl {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    (H n a b).edist (Sum.inl i) (Sum.inl j) = if i = j then 0 else 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    exact edist_eq_one_iff_adj.2 ((H_adj hab (Sum.inl i) (Sum.inl j)).2
      (Or.inl (K_adj_inl_inl hij)))

lemma H_edist_inl_inr {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    (H n a b).edist (Sum.inl i) (Sum.inr j) = if i = j ∨ (i = a ∧ j = b) then 1 else 2 := by
  by_cases hadj : i = j ∨ (i = a ∧ j = b)
  · rw [if_pos hadj]
    refine edist_eq_one_iff_adj.2 ?_
    rw [H_adj hab]
    rcases hadj with rfl | ⟨rfl, rfl⟩
    · exact Or.inl ((K_adj_inl_inr (i := i) (j := i)).2 rfl)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [if_neg hadj]
    have hij : i ≠ j := fun h => hadj (Or.inl h)
    have hH : ¬ (H n a b).Adj (Sum.inl i) (Sum.inr j) := by
      rw [H_adj hab]; simp [K_adj_inl_inr]; tauto
    refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inr j)
      (by simp [Sum.inl.injEq, hij]) hH)
    exact edist_le_two (H := H n a b) (y := Sum.inl j)
      ((H_adj hab _ _).2 (Or.inl (K_adj_inl_inl hij)))
      ((H_adj hab _ _).2 (Or.inl ((K_adj_inl_inr (i := j) (j := j)).2 rfl)))

lemma H_edist_inr_inl {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    (H n a b).edist (Sum.inr i) (Sum.inl j) = if i = j ∨ (i = b ∧ j = a) then 1 else 2 := by
  by_cases hadj : i = j ∨ (i = b ∧ j = a)
  · rw [if_pos hadj]
    refine edist_eq_one_iff_adj.2 ?_
    rw [H_adj hab]
    rcases hadj with rfl | ⟨rfl, rfl⟩
    · exact Or.inl ((K_adj_inr_inl (i := i) (j := i)).2 rfl)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rw [if_neg hadj]
    have hij : i ≠ j := fun h => hadj (Or.inl h)
    have hH : ¬ (H n a b).Adj (Sum.inr i) (Sum.inl j) := by
      rw [H_adj hab]; simp [K_adj_inr_inl]; tauto
    refine le_antisymm ?_ (two_le_edist (x := Sum.inr i) (y := Sum.inl j)
      (by simp [Sum.inr.injEq, Sum.inl.injEq, hij]) hH)
    exact edist_le_two (H := H n a b) (y := Sum.inl i)
      ((H_adj hab _ _).2 (Or.inl ((K_adj_inr_inl (i := i) (j := i)).2 rfl)))
      ((H_adj hab _ _).2 (Or.inl (K_adj_inl_inl hij)))

lemma H_edist_inr_inr {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    (H n a b).edist (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 2 else 3 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    by_cases hpair : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rw [if_pos hpair]
      have hH : ¬ (H n a b).Adj (Sum.inr i) (Sum.inr j) := by
        rw [H_adj hab]; simp [K_not_adj_inr_inr]
      refine le_antisymm ?_ (two_le_edist (x := Sum.inr i) (y := Sum.inr j)
        (by simp [Sum.inr.injEq, hij]) hH)
      rcases hpair with ⟨hia, hjb⟩ | ⟨hib, hja⟩
      · exact edist_le_two (H := H n a b) (y := Sum.inl i)
          ((H_adj hab _ _).2 (Or.inl ((K_adj_inr_inl (i := i) (j := i)).2 rfl)))
          ((H_adj hab _ _).2 (Or.inr (Or.inl ⟨by rw [hia], by rw [hjb]⟩)))
      · exact edist_le_two (H := H n a b) (y := Sum.inl j)
          ((H_adj hab _ _).2 (Or.inr (Or.inr ⟨by rw [hib], by rw [hja]⟩)))
          ((H_adj hab _ _).2 (Or.inl ((K_adj_inl_inr (i := j) (j := j)).2 rfl)))
    · rw [if_neg hpair]
      have hgt : 2 < (H n a b).edist (Sum.inr i) (Sum.inr j) := by
        rw [two_lt_edist_iff]
        refine ⟨by simp [Sum.inr.injEq, hij], ?_, ?_⟩
        · rw [H_adj hab]; simp [K_not_adj_inr_inr]
        · rw [← Set.not_nonempty_iff_eq_empty]
          rintro ⟨w, hw⟩
          rw [mem_commonNeighbors] at hw
          obtain ⟨h1, h2⟩ := hw
          rw [H_neighbors_inr hab] at h1 h2
          rcases h1 with rfl | ⟨hib, rfl⟩
          · rcases h2 with h2 | ⟨hjb, h2⟩
            · exact hij (by simpa using h2)
            · exact hpair (Or.inl ⟨by simpa using h2, hjb⟩)
          · rcases h2 with h2 | ⟨hjb, _⟩
            · exact hpair (Or.inr ⟨hib, by simpa using h2.symm⟩)
            · exact hij (hib.trans hjb.symm)
      refine le_antisymm ?_ (by rw [show (3:ℕ∞) = 2+1 by norm_num]; exact Order.add_one_le_of_lt hgt)
      exact edist_le_three (H := H n a b)
        ((H_adj hab _ _).2 (Or.inl ((K_adj_inr_inl (i := i) (j := i)).2 rfl)))
        ((H_adj hab _ _).2 (Or.inl (K_adj_inl_inl hij)))
        ((H_adj hab _ _).2 (Or.inl ((K_adj_inl_inr (i := j) (j := j)).2 rfl)))

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma K_edist_inl_inl' (n : ℕ) (i j : Fin n) :
    (K n).edist (Sum.inl i) (Sum.inl j) = if i = j then 0 else 1 := by
  by_cases hij : i = j
  · rw [if_pos hij]; rw [hij]; simp
  · rw [if_neg hij]; exact edist_eq_one_iff_adj.2 (K_adj_inl_inl hij)

lemma K_edist_inl_inr' (n : ℕ) (i j : Fin n) :
    (K n).edist (Sum.inl i) (Sum.inr j) = if i = j then 1 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij]; rw [hij]
    exact edist_eq_one_iff_adj.2 ((K_adj_inl_inr (i := j) (j := j)).2 rfl)
  · rw [if_neg hij]
    have hH : ¬ (K n).Adj (Sum.inl i) (Sum.inr j) := by rwa [K_adj_inl_inr]
    refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inr j) (by simp [Sum.inl.injEq, hij]) hH)
    exact edist_le_two (H := K n) (y := Sum.inl j) (K_adj_inl_inl hij)
      ((K_adj_inl_inr (i := j) (j := j)).2 rfl)

lemma K_edist_inr_inl' (n : ℕ) (i j : Fin n) :
    (K n).edist (Sum.inr i) (Sum.inl j) = if i = j then 1 else 2 := by
  rw [SimpleGraph.edist_comm]
  rw [K_edist_inl_inr' n j i]
  by_cases h : j = i
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun hh => h hh.symm)]

lemma K_edist_inr_inr' (n : ℕ) (i j : Fin n) :
    (K n).edist (Sum.inr i) (Sum.inr j) = if i = j then 0 else 3 := by
  by_cases hij : i = j
  · rw [if_pos hij]; rw [hij]; simp
  · rw [if_neg hij]
    have hgt : 2 < (K n).edist (Sum.inr i) (Sum.inr j) := by
      rw [two_lt_edist_iff]
      refine ⟨by simp [Sum.inr.injEq, hij], K_not_adj_inr_inr, ?_⟩
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [mem_commonNeighbors] at hw
      obtain ⟨h1, h2⟩ := hw
      cases w with
      | inl k =>
        rw [K_adj_inr_inl] at h1
        rw [K_adj_inr_inl] at h2
        exact hij (h1.trans h2.symm)
      | inr k => exact K_not_adj_inr_inr h1
    refine le_antisymm ?_ (by rw [show (3:ℕ∞) = 2+1 by norm_num]; exact Order.add_one_le_of_lt hgt)
    exact edist_le_three (H := K n) ((K_adj_inr_inl (i := i) (j := i)).2 rfl)
      (K_adj_inl_inl hij) ((K_adj_inl_inr (i := j) (j := j)).2 rfl)

lemma sum_delta_pair {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (hxy : x ≠ y) (c : ℚ) :
    ∑ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0 : ℚ) = c := by
  have hrow : ∀ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0) =
      if u = x then c else 0 := by
    intro u
    by_cases hux : u = x
    · subst hux
      rw [if_pos rfl]
      simp only [true_and]
      have hmem : y ∈ Finset.univ.erase u :=
        Finset.mem_erase.2 ⟨fun h => hxy h.symm, Finset.mem_univ y⟩
      rw [Finset.sum_ite_eq', if_pos hmem]
    · rw [if_neg hux]
      exact Finset.sum_eq_zero fun v hv => by simp [hux]
  calc ∑ u : α, ∑ v ∈ Finset.univ.erase u, (if u = x ∧ v = y then c else 0 : ℚ)
      = ∑ u : α, (if u = x then c else 0) := Finset.sum_congr rfl fun u _ => hrow u
    _ = c := by rw [Finset.sum_ite_eq']; simp


end Dangalchev2026
namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma weight_top : weight (⊤ : ℕ∞) = 0 := by simp [weight]

/-- `K n` with the matching edge `inl a — inr a` deleted. -/
abbrev E (n : ℕ) (a : Fin n) : SimpleGraph (Fin n ⊕ Fin n) :=
  (K n).deleteEdges {s(Sum.inl a, Sum.inr a)}

lemma E_adj {a : Fin n} (x y : Fin n ⊕ Fin n) :
    (E n a).Adj x y ↔ (K n).Adj x y ∧ s(x, y) ≠ s(Sum.inl a, Sum.inr a) := by
  rw [E, SimpleGraph.deleteEdges_adj]
  simp

lemma E_isolated_inr {a : Fin n} (x : Fin n ⊕ Fin n) : ¬ (E n a).Adj (Sum.inr a) x := by
  rw [E_adj]
  rintro ⟨h, hne⟩
  cases x with
  | inl j =>
    rw [K_adj_inr_inl] at h
    subst j
    exact hne Sym2.eq_swap
  | inr j => exact K_not_adj_inr_inr h

lemma E_isolated_inl {a : Fin n} (x : Fin n ⊕ Fin n) : ¬ (E n a).Adj x (Sum.inr a) := by
  intro h
  exact E_isolated_inr (a := a) x h.symm

lemma E_edist_inr_top {a : Fin n} (x : Fin n ⊕ Fin n) (hx : x ≠ Sum.inr a) :
    (E n a).edist (Sum.inr a) x = ⊤ := by
  rw [edist_eq_top_of_not_reachable]
  rintro ⟨p⟩
  cases p with
  | nil => exact hx rfl
  | cons h _ => exact E_isolated_inr (a := a) _ h

lemma E_edist_top_inr {a : Fin n} (x : Fin n ⊕ Fin n) (hx : x ≠ Sum.inr a) :
    (E n a).edist x (Sum.inr a) = ⊤ := by
  rw [SimpleGraph.edist_comm]
  exact E_edist_inr_top (a := a) x hx

lemma E_edist_inl_inl {a : Fin n} (i j : Fin n) :
    (E n a).edist (Sum.inl i) (Sum.inl j) = if i = j then 0 else 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    refine edist_eq_one_iff_adj.2 ?_
    rw [E_adj]
    refine ⟨K_adj_inl_inl hij, ?_⟩
    simp [Sym2.eq_iff]

lemma E_edist_inl_inr {a : Fin n} (i j : Fin n) :
    (E n a).edist (Sum.inl i) (Sum.inr j) =
      if j = a then ⊤ else if i = j then 1 else 2 := by
  by_cases hja : j = a
  · rw [if_pos hja, hja]
    exact E_edist_top_inr (a := a) (Sum.inl i) (by simp)
  · rw [if_neg hja]
    by_cases hij : i = j
    · rw [if_pos hij]
      refine edist_eq_one_iff_adj.2 ?_
      rw [E_adj]
      refine ⟨(K_adj_inl_inr (i := i) (j := j)).2 hij, ?_⟩
      simp [Sym2.eq_iff, hja]
    · rw [if_neg hij]
      have hH : ¬ (E n a).Adj (Sum.inl i) (Sum.inr j) := by
        rw [E_adj]
        rintro ⟨h, -⟩
        rw [K_adj_inl_inr] at h
        exact hij h
      refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inr j)
        (by simp [Sum.inl.injEq, hij]) hH)
      exact edist_le_two (H := E n a) (y := Sum.inl j)
        (by
          rw [E_adj]
          refine ⟨K_adj_inl_inl hij, ?_⟩
          simp [Sym2.eq_iff])
        (by
          rw [E_adj]
          refine ⟨(K_adj_inl_inr (i := j) (j := j)).2 rfl, ?_⟩
          simp [Sym2.eq_iff, hja])

lemma E_edist_inr_inl {a : Fin n} (i j : Fin n) :
    (E n a).edist (Sum.inr i) (Sum.inl j) =
      if i = a then ⊤ else if i = j then 1 else 2 := by
  rw [edist_comm, E_edist_inl_inr (a := a) j i]
  by_cases h : i = a
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    by_cases hij : j = i
    · rw [if_pos hij, if_pos hij.symm]
    · rw [if_neg hij, if_neg (fun hh => hij hh.symm)]

lemma E_edist_inr_inr {a : Fin n} (i j : Fin n) :
    (E n a).edist (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else if i = a ∨ j = a then ⊤ else 3 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    by_cases hia : i = a ∨ j = a
    · rw [if_pos hia]
      rcases hia with hia | hja
      · rw [hia] at hij ⊢
        refine E_edist_inr_top (a := a) (Sum.inr j) ?_
        simp [show j ≠ a from fun h => hij h.symm]
      · rw [hja] at hij ⊢
        exact E_edist_top_inr (a := a) (Sum.inr i) (by simpa using hij)
    · rw [if_neg hia]
      have hH : ¬ (E n a).Adj (Sum.inr i) (Sum.inr j) := by
        rw [E_adj]
        rintro ⟨h, -⟩
        exact K_not_adj_inr_inr h
      have hgt : 2 < (E n a).edist (Sum.inr i) (Sum.inr j) := by
        rw [two_lt_edist_iff]
        refine ⟨by simp [Sum.inr.injEq, hij], hH, ?_⟩
        rw [← Set.not_nonempty_iff_eq_empty]
        rintro ⟨w, hw⟩
        rw [mem_commonNeighbors] at hw
        obtain ⟨h1, h2⟩ := hw
        rw [E_adj] at h1 h2
        obtain ⟨h1, -⟩ := h1
        obtain ⟨h2, -⟩ := h2
        cases w with
        | inl k =>
          rw [K_adj_inr_inl] at h1
          rw [K_adj_inr_inl] at h2
          exact hij (h1.trans h2.symm)
        | inr k => exact K_not_adj_inr_inr h1
      refine le_antisymm ?_ (by rw [show (3:ℕ∞) = 2+1 by norm_num]; exact Order.add_one_le_of_lt hgt)
      exact edist_le_three (H := E n a)
        (by rw [E_adj]; refine ⟨(K_adj_inr_inl (i := i) (j := i)).2 rfl, ?_⟩; simp [Sym2.eq_iff, show i ≠ a from fun h => hia (Or.inl h)])
        (by rw [E_adj]; refine ⟨K_adj_inl_inl hij, ?_⟩; simp [Sym2.eq_iff])
        (by rw [E_adj]; refine ⟨(K_adj_inl_inr (i := j) (j := j)).2 rfl, ?_⟩; simp [Sym2.eq_iff, show j ≠ a from fun h => hia (Or.inr h)])

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma sum_erase_inr {n : ℕ} (a : Fin n) (g : Fin n ⊕ Fin n → ℚ) :
    ∑ v ∈ Finset.univ.erase (Sum.inr a), g v =
      ∑ j : Fin n, g (Sum.inl j) + ∑ j ∈ Finset.univ.erase a, g (Sum.inr j) := by
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin n ⊕ Fin n)) g
    (Finset.mem_univ (Sum.inr a))
  have h2 := Finset.sum_erase_add (Finset.univ : Finset (Fin n)) (fun j => g (Sum.inr j))
    (Finset.mem_univ a)
  rw [Fintype.sum_sum_type] at h1
  linarith

lemma row_inr {n : ℕ} (a : Fin n) :
    ∑ v ∈ Finset.univ.erase (Sum.inr a), weight ((K n).edist (Sum.inr a) v) =
      (3 * (n : ℚ) + 1) / 8 := by
  have hn1 : 1 ≤ n := by have := a.isLt; omega
  rw [sum_erase_inr]
  have h1 : ∑ j : Fin n, weight ((K n).edist (Sum.inr a) (Sum.inl j)) = ((n : ℚ) + 1) / 4 := by
    have h : ∀ j : Fin n, weight ((K n).edist (Sum.inr a) (Sum.inl j)) =
        (if j = a then (1 / 2 : ℚ) else 1 / 4) := by
      intro j
      rw [K_edist_inr_inl' n a j]
      by_cases hj : j = a
      · rw [if_pos (show a = j from hj.symm), weight_one, if_pos hj]
      · rw [if_neg (show ¬ (a = j) from fun h => hj h.symm), weight_two, if_neg hj]
    rw [Finset.sum_congr rfl fun j _ => h j]
    have h2 : ∀ j : Fin n, (if j = a then (1 / 2 : ℚ) else 1 / 4) =
        (1 / 4 : ℚ) + (if j = a then 1 / 4 else 0) := by
      intro j; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_ite_eq']
    simp
    ring
  have h2 : ∑ j ∈ Finset.univ.erase a, weight ((K n).edist (Sum.inr a) (Sum.inr j)) =
      ((n : ℚ) - 1) / 8 := by
    have h : ∀ j ∈ Finset.univ.erase a, weight ((K n).edist (Sum.inr a) (Sum.inr j)) =
        (1 / 8 : ℚ) := by
      intro j hj
      rw [K_edist_inr_inr' n a j]
      have hja : j ≠ a := (Finset.mem_erase.1 hj).1
      simp [show ¬ (a = j) from fun h => hja h.symm, weight_three]
    rw [Finset.sum_congr rfl h, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Nat.cast_sub hn1]
    ring
  rw [h1, h2]
  ring

set_option maxHeartbeats 1000000 in
lemma closeness_E {a : Fin n} :
    closeness (E n a) = closeness (K n) - (3 * (n : ℚ) + 1) / 4 := by
  have hpoint : ∀ u v : Fin n ⊕ Fin n, u ≠ v →
      weight ((E n a).edist u v) =
      (if u = Sum.inr a ∨ v = Sum.inr a then 0 else weight ((K n).edist u v)) := by
    intro u v huv
    rcases u with i | i <;> rcases v with j | j
    · rw [if_neg (by simp), E_edist_inl_inl (a := a) i j, K_edist_inl_inl' n i j]
    · by_cases hja : j = a
      · rw [hja, if_pos (Or.inr rfl), E_edist_inl_inr (a := a) i a]
        simp [weight_top]
      · rw [if_neg (by simp [hja]), E_edist_inl_inr (a := a) i j, if_neg hja, K_edist_inl_inr' n i j]
    · by_cases hia : i = a
      · rw [hia, if_pos (Or.inl rfl), E_edist_inr_inl (a := a) a j]
        simp [weight_top]
      · rw [if_neg (by simp [hia]), E_edist_inr_inl (a := a) i j, if_neg hia, K_edist_inr_inl' n i j]
    · by_cases hij : i = j
      · exact absurd (by simp [hij]) huv
      · by_cases hia : i = a ∨ j = a
        · rcases hia with hia | hja
          · rw [hia] at hij ⊢
            rw [if_pos (by simp), E_edist_inr_inr (a := a) a j]
            simp [hij, weight_top]
          · rw [hja] at hij ⊢
            rw [if_pos (by simp), E_edist_inr_inr (a := a) i a]
            simp [hij, weight_top]
        · rw [if_neg (by simpa using hia), E_edist_inr_inr (a := a) i j, if_neg hia, if_neg hij,
            K_edist_inr_inr' n i j, if_neg hij]
  have hclose : closeness (E n a) = ∑ u, ∑ v ∈ Finset.univ.erase u,
      (if u = Sum.inr a ∨ v = Sum.inr a then 0 else weight ((K n).edist u v)) := by
    simp only [closeness]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv =>
      hpoint u v (fun h => (Finset.mem_erase.1 hv).1 h.symm)
  have hsub : ∀ u v : Fin n ⊕ Fin n,
      (if u = Sum.inr a ∨ v = Sum.inr a then 0 else weight ((K n).edist u v)) =
      weight ((K n).edist u v) -
        (if u = Sum.inr a ∨ v = Sum.inr a then weight ((K n).edist u v) else 0) := by
    intro u v; split_ifs <;> ring
  have hcol : (∑ u ∈ Finset.univ.erase (Sum.inr a), weight ((K n).edist u (Sum.inr a))) =
      ∑ v ∈ Finset.univ.erase (Sum.inr a), weight ((K n).edist (Sum.inr a) v) := by
    apply Finset.sum_congr rfl
    intro u _
    rw [SimpleGraph.edist_comm]
  have hinner : ∀ u ∈ Finset.univ.erase (Sum.inr a),
      ∑ v ∈ Finset.univ.erase u,
        (if u = Sum.inr a ∨ v = Sum.inr a then weight ((K n).edist u v) else 0) =
      weight ((K n).edist u (Sum.inr a)) := by
    intro u hu
    have hne : u ≠ Sum.inr a := (Finset.mem_erase.1 hu).1
    rw [show (∑ v ∈ Finset.univ.erase u,
        (if u = Sum.inr a ∨ v = Sum.inr a then weight ((K n).edist u v) else 0)) =
        ∑ v ∈ Finset.univ.erase u, (if v = Sum.inr a then weight ((K n).edist u v) else 0) by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v = Sum.inr a
      · rw [if_pos (Or.inr hv), if_pos hv]
      · rw [if_neg (fun h => h.elim (fun h1 => hne h1) hv), if_neg hv]]
    rw [Finset.sum_ite_eq',
      if_pos (Finset.mem_erase.2 ⟨fun h => hne h.symm, Finset.mem_univ _⟩)]
  have hterm : ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inr a),
      ((if (Sum.inr a : Fin n ⊕ Fin n) = Sum.inr a ∨ v = Sum.inr a then
        weight ((K n).edist (Sum.inr a) v) else 0) : ℚ) =
      ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inr a),
        weight ((K n).edist (Sum.inr a) v) := by
    apply Finset.sum_congr rfl
    intro v _
    simp
  have hdouble : (∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      ((if u = Sum.inr a ∨ v = Sum.inr a then weight ((K n).edist u v) else 0) : ℚ)) =
      2 * ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase (Sum.inr a),
        weight ((K n).edist (Sum.inr a) v) := by
    rw [← Finset.sum_erase_add (Finset.univ)
      (fun u => ∑ v ∈ Finset.univ.erase u,
        (if u = Sum.inr a ∨ v = Sum.inr a then weight ((K n).edist u v) else 0))
      (Finset.mem_univ (Sum.inr a))]
    rw [hterm]
    have : (∑ u ∈ Finset.univ.erase (Sum.inr a),
        ∑ v ∈ Finset.univ.erase u,
          (if u = Sum.inr a ∨ v = Sum.inr a then weight ((K n).edist u v) else 0)) =
        ∑ u ∈ Finset.univ.erase (Sum.inr a), weight ((K n).edist u (Sum.inr a)) :=
      Finset.sum_congr rfl hinner
    rw [this, hcol]
    ring
  rw [hclose]
  calc ∑ u, ∑ v ∈ Finset.univ.erase u,
        (if u = Sum.inr a ∨ v = Sum.inr a then 0 else weight ((K n).edist u v))
      = ∑ u, ∑ v ∈ Finset.univ.erase u,
          (weight ((K n).edist u v) -
            (if u = Sum.inr a ∨ v = Sum.inr a then weight ((K n).edist u v) else 0)) := by
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsub u v
    _ = closeness (K n) - 2 * ∑ v ∈ Finset.univ.erase (Sum.inr a),
          weight ((K n).edist (Sum.inr a) v) := by
        simp only [closeness, Finset.sum_sub_distrib]
        rw [hdouble]
    _ = closeness (K n) - (3 * (n : ℚ) + 1) / 4 := by
        rw [row_inr]
        ring

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma edist_le_of_le {V : Type*} {G H : SimpleGraph V} (h : H ≤ G) (u v : V) :
    G.edist u v ≤ H.edist u v := by
  by_cases hr : H.edist u v = ⊤
  · simp [hr]
  · obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top hr
    rw [← hp]
    simpa using edist_le (p.map (SimpleGraph.Hom.ofLE h))

lemma edist_le_four {W : Type*} {H : SimpleGraph W} {x y z w t : W}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) (h4 : H.Adj w t) :
    H.edist x t ≤ 4 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 .nil))))).trans (by simp)

lemma edist_le_three_cases {W : Type*} {H : SimpleGraph W} {x y : W}
    (h : H.edist x y ≤ 3) :
    x = y ∨ H.Adj x y ∨ (∃ w, H.Adj x w ∧ H.Adj w y) ∨
      (∃ w z, H.Adj x w ∧ H.Adj w z ∧ H.Adj z y) := by
  lift H.edist x y to ℕ using ne_top_of_le_ne_top (by simp) h with k hk
  have hk3 : k ≤ 3 := by exact_mod_cast h
  interval_cases k
  · exact Or.inl (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact Or.inr (Or.inl (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm))
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
    cases p with
    | cons h1 p1 =>
      cases p1 with
      | cons h2 p2 =>
        cases p2 with
        | nil => exact Or.inr (Or.inr (Or.inl ⟨_, h1, h2⟩))
        | cons => simp at hp
      | nil => simp at hp
    | nil => simp at hp
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
    cases p with
    | cons h1 p1 =>
      cases p1 with
      | cons h2 p2 =>
        cases p2 with
        | cons h3 p3 =>
          cases p3 with
          | nil => exact Or.inr (Or.inr (Or.inr ⟨_, _, h1, h2, h3⟩))
          | cons => simp at hp
        | nil => simp at hp
      | nil => simp at hp
    | nil => simp at hp

lemma three_lt_edist {W : Type*} {H : SimpleGraph W} {x y : W} (hne : x ≠ y)
    (h : ∀ w, H.Adj x w → 2 < H.edist w y) : 3 < H.edist x y := by
  by_contra hle
  rw [not_lt] at hle
  rcases edist_le_three_cases hle with rfl | hadj | ⟨w, h1, h2⟩ | ⟨w, z, h1, h2, h3⟩
  · exact hne rfl
  · have := h y hadj
    rw [edist_self] at this
    norm_num at this
  · have := h w h1
    rw [edist_eq_one_iff_adj.2 h2] at this
    norm_num at this
  · have hle2 : H.edist w y ≤ 2 := edist_le_two h2 h3
    exact absurd (h w h1) (not_lt_of_ge hle2)

lemma exists_ne_pair {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
  have hcard : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h2 : ({a, b} : Finset (Fin n)).card ≤ 2 := by
      by_cases hab : a = b
      · simp [hab]
      · rw [Finset.card_pair hab]
    omega
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨c, fun h => hc ?_, fun h => hc ?_⟩
  · rw [h]; simp
  · rw [h]; simp

/-- `K n` with the edge `inl a — inl b` deleted. -/
abbrev D (n : ℕ) (a b : Fin n) : SimpleGraph (Fin n ⊕ Fin n) :=
  (K n).deleteEdges {s(Sum.inl a, Sum.inl b)}

lemma D_adj {a b : Fin n} (x y : Fin n ⊕ Fin n) :
    (D n a b).Adj x y ↔ (K n).Adj x y ∧ s(x, y) ≠ s(Sum.inl a, Sum.inl b) := by
  rw [D, SimpleGraph.deleteEdges_adj]
  simp

lemma D_neighbors_inr {a b : Fin n} (j : Fin n) (w : Fin n ⊕ Fin n) :
    (D n a b).Adj (Sum.inr j) w ↔ w = Sum.inl j := by
  rw [D_adj]
  constructor
  · rintro ⟨h, -⟩
    cases w with
    | inl k => rw [K_adj_inr_inl] at h; simp [h]
    | inr k => exact absurd h K_not_adj_inr_inr
  · rintro rfl
    refine ⟨(K_adj_inr_inl (i := j) (j := j)).2 rfl, ?_⟩
    simp [Sym2.eq_iff]

lemma D_edist_inl_inl {a b : Fin n} (hab : a ≠ b) (hn : 3 ≤ n) (i j : Fin n) :
    (D n a b).edist (Sum.inl i) (Sum.inl j) =
      if i = j then 0 else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 2 else 1 := by
  by_cases hij : i = j
  · rw [if_pos hij, hij]; simp
  · rw [if_neg hij]
    by_cases hpair : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rw [if_pos hpair]
      have hH : ¬ (D n a b).Adj (Sum.inl i) (Sum.inl j) := by
        rw [D_adj]
        rintro ⟨-, hne⟩
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne rfl
        · exact hne (by simp [Sym2.eq_swap])
      refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inl j)
        (by simp [Sum.inl.injEq, hij]) hH)
      obtain ⟨c, hca, hcb⟩ := exists_ne_pair hn a b
      rcases hpair with ⟨hia, hjb⟩ | ⟨hib, hja⟩
      · rw [hia, hjb]
        exact edist_le_two (H := D n a b) (y := Sum.inl c)
          (by rw [D_adj]; exact ⟨K_adj_inl_inl (Ne.symm hca), by simp [Sym2.eq_iff, hcb, hab]⟩)
          (by rw [D_adj]; exact ⟨K_adj_inl_inl hcb, by simp [Sym2.eq_iff, hca, hcb, show b ≠ a from fun h => hab h.symm]⟩)
      · rw [hib, hja]
        exact edist_le_two (H := D n a b) (y := Sum.inl c)
          (by rw [D_adj]; exact ⟨K_adj_inl_inl (Ne.symm hcb), by simp [Sym2.eq_iff, hcb, hca, show b ≠ a from fun h => hab h.symm]⟩)
          (by rw [D_adj]; exact ⟨K_adj_inl_inl hca, by simp [Sym2.eq_iff, hca, hcb, hab]⟩)
    · rw [if_neg hpair]
      refine edist_eq_one_iff_adj.2 ?_
      rw [D_adj]
      refine ⟨K_adj_inl_inl hij, ?_⟩
      intro h
      rw [Sym2.eq_iff] at h
      simp only [Sum.inl.injEq] at h
      exact hpair h
lemma D_edist_inl_inr {a b : Fin n} (hab : a ≠ b) (hn : 3 ≤ n) (i j : Fin n) :
    (D n a b).edist (Sum.inl i) (Sum.inr j) =
      if i = j then 1 else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 3 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    refine edist_eq_one_iff_adj.2 ?_
    rw [D_adj]
    refine ⟨(K_adj_inl_inr (i := i) (j := j)).2 hij, ?_⟩
    simp [Sym2.eq_iff]
  · rw [if_neg hij]
    by_cases hpair : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rw [if_pos hpair]
      have hH : ¬ (D n a b).Adj (Sum.inl i) (Sum.inr j) := by
        rw [D_adj]
        rintro ⟨h, -⟩
        rw [K_adj_inl_inr] at h
        exact hij h
      obtain ⟨c, hca, hcb⟩ := exists_ne_pair hn a b
      rcases hpair with ⟨hia, hjb⟩ | ⟨hib, hja⟩
      · rw [hia, hjb] at hH ⊢
        refine le_antisymm ?_ ?_
        · exact edist_le_three (H := D n a b)
            (by rw [D_adj]; exact ⟨K_adj_inl_inl (Ne.symm hca), by simp [Sym2.eq_iff, hcb, hab]⟩)
            (by rw [D_adj]; exact ⟨K_adj_inl_inl hcb, by simp [Sym2.eq_iff, hca, hcb, show b ≠ a from fun h => hab h.symm]⟩)
            (by rw [D_adj]; exact ⟨(K_adj_inl_inr (i := b) (j := b)).2 rfl, by simp [Sym2.eq_iff]⟩)
        · have hgt : 2 < (D n a b).edist (Sum.inl a) (Sum.inr b) := by
            rw [two_lt_edist_iff]
            refine ⟨by simp [hab], hH, ?_⟩
            rw [← Set.not_nonempty_iff_eq_empty]
            rintro ⟨w, hw⟩
            rw [mem_commonNeighbors] at hw
            obtain ⟨h1, h2⟩ := hw
            rw [D_neighbors_inr] at h2
            subst w
            -- h1 : D.Adj (inl a) (inl b) which is false
            rw [D_adj] at h1
            obtain ⟨-, hne⟩ := h1
            exact hne rfl
          rw [show (3:ℕ∞) = 2+1 by norm_num]
          exact Order.add_one_le_of_lt hgt
      · rw [hib, hja] at hH ⊢
        refine le_antisymm ?_ ?_
        · exact edist_le_three (H := D n a b)
            (by rw [D_adj]; exact ⟨K_adj_inl_inl (Ne.symm hcb), by simp [Sym2.eq_iff, hcb, hca, show b ≠ a from fun h => hab h.symm]⟩)
            (by rw [D_adj]; exact ⟨K_adj_inl_inl hca, by simp [Sym2.eq_iff, hca, hcb, hab]⟩)
            (by rw [D_adj]; exact ⟨(K_adj_inl_inr (i := a) (j := a)).2 rfl, by simp [Sym2.eq_iff]⟩)
        · have hgt : 2 < (D n a b).edist (Sum.inl b) (Sum.inr a) := by
            rw [two_lt_edist_iff]
            refine ⟨by simp [hab], hH, ?_⟩
            rw [← Set.not_nonempty_iff_eq_empty]
            rintro ⟨w, hw⟩
            rw [mem_commonNeighbors] at hw
            obtain ⟨h1, h2⟩ := hw
            rw [D_neighbors_inr] at h2
            subst w
            rw [D_adj] at h1
            obtain ⟨-, hne⟩ := h1
            exact hne (by simp [Sym2.eq_swap])
          rw [show (3:ℕ∞) = 2+1 by norm_num]
          exact Order.add_one_le_of_lt hgt
    · rw [if_neg hpair]
      have hH : ¬ (D n a b).Adj (Sum.inl i) (Sum.inr j) := by
        rw [D_adj]
        rintro ⟨h, -⟩
        rw [K_adj_inl_inr] at h
        exact hij h
      refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inr j)
        (by simp [Sum.inl.injEq, hij]) hH)
      exact edist_le_two (H := D n a b) (y := Sum.inl j)
        (by rw [D_adj]; exact ⟨K_adj_inl_inl hij, by
          intro h; rw [Sym2.eq_iff] at h; simp only [Sum.inl.injEq] at h; exact hpair h⟩)
        (by rw [D_adj]; exact ⟨(K_adj_inl_inr (i := j) (j := j)).2 rfl, by simp [Sym2.eq_iff]⟩)

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma D_edist_inr_inl {a b : Fin n} (hab : a ≠ b) (hn : 3 ≤ n) (i j : Fin n) :
    (D n a b).edist (Sum.inr i) (Sum.inl j) =
      if i = j then 1 else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 3 else 2 := by
  rw [edist_comm, D_edist_inl_inr hab hn j i]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm]
  · rw [if_neg hij]
    by_cases hpair : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · have hpair' : (j = a ∧ i = b) ∨ (j = b ∧ i = a) := by tauto
      rw [if_pos hpair, if_pos hpair', if_neg (fun h => hij h.symm)]
    · have hpair' : ¬ ((j = a ∧ i = b) ∨ (j = b ∧ i = a)) := by tauto
      rw [if_neg hpair, if_neg hpair', if_neg (fun h => hij h.symm)]

lemma D_edist_inr_inr {a b : Fin n} (hab : a ≠ b) (hn : 3 ≤ n) (i j : Fin n) :
    (D n a b).edist (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 4 else 3 := by
  by_cases hij : i = j
  · rw [if_pos hij, hij]; simp
  · rw [if_neg hij]
    by_cases hpair : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rw [if_pos hpair]
      have hH : ¬ (D n a b).Adj (Sum.inr i) (Sum.inr j) := by
        rw [D_adj]; rintro ⟨h, -⟩; exact K_not_adj_inr_inr h
      have hgt : 3 < (D n a b).edist (Sum.inr i) (Sum.inr j) := by
        apply three_lt_edist (hne := by simp [Sum.inr.injEq, hij])
        intro w hw
        rw [D_neighbors_inr] at hw
        subst w
        rcases hpair with ⟨hia, hjb⟩ | ⟨hib, hja⟩
        · rw [hia, hjb, D_edist_inl_inr hab hn a b]
          simp [hab]; norm_num
        · rw [hib, hja, D_edist_inl_inr hab hn b a]
          simp [show b ≠ a from fun h => hab h.symm]; norm_num
      refine le_antisymm ?_ (by rw [show (4:ℕ∞) = 3+1 by norm_num]; exact Order.add_one_le_of_lt hgt)
      obtain ⟨c, hca, hcb⟩ := exists_ne_pair hn a b
      rcases hpair with ⟨hia, hjb⟩ | ⟨hib, hja⟩
      · rw [hia, hjb]
        exact edist_le_four (H := D n a b)
          (by rw [D_adj]; exact ⟨(K_adj_inr_inl (i := a) (j := a)).2 rfl, by simp [Sym2.eq_iff]⟩)
          (by rw [D_adj]; exact ⟨K_adj_inl_inl (Ne.symm hca), by simp [Sym2.eq_iff, hcb, hab]⟩)
          (by rw [D_adj]; exact ⟨K_adj_inl_inl hcb, by simp [Sym2.eq_iff, hca, hcb, show b ≠ a from fun h => hab h.symm]⟩)
          (by rw [D_adj]; exact ⟨(K_adj_inl_inr (i := b) (j := b)).2 rfl, by simp [Sym2.eq_iff]⟩)
      · rw [hib, hja]
        exact edist_le_four (H := D n a b)
          (by rw [D_adj]; exact ⟨(K_adj_inr_inl (i := b) (j := b)).2 rfl, by simp [Sym2.eq_iff]⟩)
          (by rw [D_adj]; exact ⟨K_adj_inl_inl (Ne.symm hcb), by simp [Sym2.eq_iff, show b ≠ a from fun h => hab h.symm, hca]⟩)
          (by rw [D_adj]; exact ⟨K_adj_inl_inl hca, by simp [Sym2.eq_iff, hca, hcb, hab]⟩)
          (by rw [D_adj]; exact ⟨(K_adj_inl_inr (i := a) (j := a)).2 rfl, by simp [Sym2.eq_iff]⟩)
    · rw [if_neg hpair]
      have hH : ¬ (D n a b).Adj (Sum.inr i) (Sum.inr j) := by
        rw [D_adj]; rintro ⟨h, -⟩; exact K_not_adj_inr_inr h
      have hgt : 2 < (D n a b).edist (Sum.inr i) (Sum.inr j) := by
        rw [two_lt_edist_iff]
        refine ⟨by simp [Sum.inr.injEq, hij], hH, ?_⟩
        rw [← Set.not_nonempty_iff_eq_empty]
        rintro ⟨w, hw⟩
        rw [mem_commonNeighbors] at hw
        obtain ⟨h1, h2⟩ := hw
        rw [D_neighbors_inr] at h1 h2
        rw [h1] at h2
        exact hij (Sum.inl.inj h2)
      refine le_antisymm ?_ (by rw [show (3:ℕ∞) = 2+1 by norm_num]; exact Order.add_one_le_of_lt hgt)
      exact edist_le_three (H := D n a b)
        (by rw [D_adj]; exact ⟨(K_adj_inr_inl (i := i) (j := i)).2 rfl, by simp [Sym2.eq_iff]⟩)
        (by rw [D_adj]; exact ⟨K_adj_inl_inl hij, by
          intro h; rw [Sym2.eq_iff] at h; simp only [Sum.inl.injEq] at h; exact hpair h⟩)
        (by rw [D_adj]; exact ⟨(K_adj_inl_inr (i := j) (j := j)).2 rfl, by simp [Sym2.eq_iff]⟩)

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

lemma weight_four : weight 4 = (1/16 : ℚ) := by norm_num [weight]

lemma not_eq_and_eq {α : Type*} {x y z : α} (h : y ≠ z) : ¬ (x = y ∧ x = z) := by
  rintro ⟨h1, h2⟩
  exact h (h1.symm.trans h2)

set_option maxHeartbeats 2000000 in
lemma closeness_D {a b : Fin n} (hab : a ≠ b) (hn : 3 ≤ n) :
    closeness (D n a b) = closeness (K n) - (9/8 : ℚ) := by
  have hdiff : ∀ u v : Fin n ⊕ Fin n,
      weight ((K n).edist u v) = weight ((D n a b).edist u v) +
        ((if u = Sum.inl a ∧ v = Sum.inl b then (1/4 : ℚ) else 0) +
         (if u = Sum.inl b ∧ v = Sum.inl a then (1/4 : ℚ) else 0) +
         (if u = Sum.inl a ∧ v = Sum.inr b then (1/8 : ℚ) else 0) +
         (if u = Sum.inl b ∧ v = Sum.inr a then (1/8 : ℚ) else 0) +
         (if u = Sum.inr a ∧ v = Sum.inl b then (1/8 : ℚ) else 0) +
         (if u = Sum.inr b ∧ v = Sum.inl a then (1/8 : ℚ) else 0) +
         (if u = Sum.inr a ∧ v = Sum.inr b then (1/16 : ℚ) else 0) +
         (if u = Sum.inr b ∧ v = Sum.inr a then (1/16 : ℚ) else 0)) := by
    intro u v
    rcases u with i | i <;> rcases v with j | j
    · rw [K_edist_inl_inl' n i j, D_edist_inl_inl hab hn i j]
      by_cases hij : i = j <;> by_cases h1 : i = a ∧ j = b <;> by_cases h2 : i = b ∧ j = a <;>
        simp [hij, h1, h2, weight_zero, weight_one, weight_two, weight_three, weight_four, hab, Ne.symm hab, not_eq_and_eq hab, not_eq_and_eq (Ne.symm hab)] <;> norm_num
    · rw [K_edist_inl_inr' n i j, D_edist_inl_inr hab hn i j]
      by_cases hij : i = j <;> by_cases h1 : i = a ∧ j = b <;> by_cases h2 : i = b ∧ j = a <;>
        simp [hij, h1, h2, weight_one, weight_two, weight_three, weight_four, hab, Ne.symm hab, not_eq_and_eq hab, not_eq_and_eq (Ne.symm hab)] <;> norm_num
    · rw [K_edist_inr_inl' n i j, D_edist_inr_inl hab hn i j]
      by_cases hij : i = j <;> by_cases h1 : i = a ∧ j = b <;> by_cases h2 : i = b ∧ j = a <;>
        simp [hij, h1, h2, weight_one, weight_two, weight_three, weight_four, hab, Ne.symm hab, not_eq_and_eq hab, not_eq_and_eq (Ne.symm hab)] <;> norm_num
    · rw [K_edist_inr_inr' n i j, D_edist_inr_inr hab hn i j]
      by_cases hij : i = j <;> by_cases h1 : i = a ∧ j = b <;> by_cases h2 : i = b ∧ j = a <;>
        simp [hij, h1, h2, weight_zero, weight_two, weight_three, weight_four, hab, Ne.symm hab, not_eq_and_eq hab, not_eq_and_eq (Ne.symm hab)] <;> norm_num
  have hK : closeness (K n) = closeness (D n a b) + (9/8 : ℚ) := by
    calc
      closeness (K n)
          = ∑ u, ∑ v ∈ Finset.univ.erase u,
              (weight ((D n a b).edist u v) +
               ((if u = Sum.inl a ∧ v = Sum.inl b then (1/4 : ℚ) else 0) +
                (if u = Sum.inl b ∧ v = Sum.inl a then (1/4 : ℚ) else 0) +
                (if u = Sum.inl a ∧ v = Sum.inr b then (1/8 : ℚ) else 0) +
                (if u = Sum.inl b ∧ v = Sum.inr a then (1/8 : ℚ) else 0) +
                (if u = Sum.inr a ∧ v = Sum.inl b then (1/8 : ℚ) else 0) +
                (if u = Sum.inr b ∧ v = Sum.inl a then (1/8 : ℚ) else 0) +
                (if u = Sum.inr a ∧ v = Sum.inr b then (1/16 : ℚ) else 0) +
                (if u = Sum.inr b ∧ v = Sum.inr a then (1/16 : ℚ) else 0))) := by
            simp only [Dangalchev2026.closeness]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hdiff u v
      _ = closeness (D n a b) + (9/8 : ℚ) := by
            simp only [Dangalchev2026.closeness, Finset.sum_add_distrib]
            rw [sum_delta_pair (Sum.inl a) (Sum.inl b) (fun h => hab (Sum.inl.inj h)),
                sum_delta_pair (Sum.inl b) (Sum.inl a) (fun h => hab (Sum.inl.inj h).symm),
                sum_delta_pair (Sum.inl a) (Sum.inr b) (by simp),
                sum_delta_pair (Sum.inl b) (Sum.inr a) (by simp),
                sum_delta_pair (Sum.inr a) (Sum.inl b) (by simp),
                sum_delta_pair (Sum.inr b) (Sum.inl a) (by simp),
                sum_delta_pair (Sum.inr a) (Sum.inr b) (fun h => hab (Sum.inr.inj h)),
                sum_delta_pair (Sum.inr b) (Sum.inr a) (fun h => hab (Sum.inr.inj h).symm)]
            norm_num
  linarith

end Dangalchev2026

open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) (hn : 3 ≤ n) :
    residual (compPrism (⊤ : SimpleGraph (Fin n))) =
      (((9 * (n : ℚ) ^ 2 - 7 * n - 2) / 8 : ℚ) : WithTop ℚ) := by
  have hC : closeness (Dangalchev2026.K n) = (9 * (n : ℚ) ^ 2 - n) / 8 := thm3 n
  have h3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [Dangalchev2026.residual]
  refine le_antisymm ?_ ?_
  · let i0 : Fin n := ⟨0, by omega⟩
    have hmem : s(Sum.inl i0, Sum.inr i0) ∈ (Dangalchev2026.K n).edgeFinset := by
      rw [mem_edgeFinset, mem_edgeSet]
      exact (Dangalchev2026.K_adj_inl_inr (i := i0) (j := i0)).2 rfl
    have hle := Finset.inf_le (s := (Dangalchev2026.K n).edgeFinset)
      (f := fun e => ((closeness ((Dangalchev2026.K n).deleteEdges {e}) : ℚ) : WithTop ℚ)) hmem
    refine hle.trans ?_
    change ((closeness (Dangalchev2026.E n i0) : ℚ) : WithTop ℚ) ≤
      (((9 * (n : ℚ) ^ 2 - 7 * n - 2) / 8 : ℚ) : WithTop ℚ)
    rw [Dangalchev2026.closeness_E, hC]
    rw [WithTop.coe_le_coe]
    nlinarith
  · apply Finset.le_inf
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet] at he
      rcases u with i | i <;> rcases v with j | j
      · have hij : i ≠ j := by
          rintro rfl
          exact (Dangalchev2026.K n).loopless.irrefl _ he
        rw [Dangalchev2026.closeness_D hij hn, hC]
        rw [WithTop.coe_le_coe]
        nlinarith
      · rw [Dangalchev2026.K_adj_inl_inr] at he
        rw [he]
        rw [Dangalchev2026.closeness_E, hC]
        rw [WithTop.coe_le_coe]
        nlinarith
      · rw [Dangalchev2026.K_adj_inr_inl] at he
        rw [he, Sym2.eq_swap]
        rw [Dangalchev2026.closeness_E, hC]
        rw [WithTop.coe_le_coe]
        nlinarith
      · exact absurd he Dangalchev2026.K_not_adj_inr_inr
