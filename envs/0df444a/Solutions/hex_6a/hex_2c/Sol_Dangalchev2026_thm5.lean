-- Prove2me | solution 1 for Dangalchev2026.thm5
-- status  : ACCEPTED   (prove)
-- author  : @koehnef
-- created : 2026-12-11T11:33:15.949006+00:00
-- url     : https://prove2.me/submissions/5f8571ef-0cef-4eb6-8670-04a27bd91bb1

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
  rw [edist_comm]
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

set_option maxHeartbeats 1000000 in
lemma closeness_H_cross {a b : Fin n} (hab : a ≠ b) :
    closeness (H n a b) = closeness (K n) + (3/4 : ℚ) := by
  have hdiff : ∀ u v : Fin n ⊕ Fin n,
      weight ((H n a b).edist u v) = weight ((K n).edist u v) +
        ((if u = Sum.inl a ∧ v = Sum.inr b then (1/4 : ℚ) else 0) +
         (if u = Sum.inr b ∧ v = Sum.inl a then (1/4 : ℚ) else 0) +
         (if u = Sum.inr a ∧ v = Sum.inr b then (1/8 : ℚ) else 0) +
         (if u = Sum.inr b ∧ v = Sum.inr a then (1/8 : ℚ) else 0)) := by
    intro u v
    rcases u with i | i <;> rcases v with j | j
    · rw [H_edist_inl_inl hab i j, K_edist_inl_inl' n i j]
      by_cases hij : i = j <;> simp [hij, weight_zero, weight_one]
    · rw [H_edist_inl_inr hab i j, K_edist_inl_inr' n i j]
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, if_false,
        Sum.inr_ne_inl, Sum.inl_ne_inr]
      by_cases hij : i = j
      · by_cases hpair : i = a ∧ j = b
        · exact absurd (hpair.1.symm.trans (hij.trans hpair.2)) hab
        · rw [if_pos (Or.inl hij), if_pos hij, if_neg hpair]
          simp [weight_one]
      · by_cases hpair : i = a ∧ j = b
        · rw [if_pos (Or.inr hpair), if_neg hij, if_pos hpair]
          simp [weight_one, weight_two]; norm_num
        · rw [if_neg (fun h => h.elim (fun hh => hij hh) hpair), if_neg hij, if_neg hpair]
          simp [weight_two]
    · rw [H_edist_inr_inl hab i j, K_edist_inr_inl' n i j]
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, if_false,
        Sum.inr_ne_inl, Sum.inl_ne_inr]
      by_cases hij : i = j
      · by_cases hpair : i = b ∧ j = a
        · exact absurd ((hpair.1.symm.trans (hij.trans hpair.2)).symm) hab
        · rw [if_pos (Or.inl hij), if_pos hij, if_neg hpair]
          simp [weight_one]
      · by_cases hpair : i = b ∧ j = a
        · rw [if_pos (Or.inr hpair), if_neg hij, if_pos hpair]
          simp [weight_one, weight_two]; norm_num
        · rw [if_neg (fun h => h.elim (fun hh => hij hh) hpair), if_neg hij, if_neg hpair]
          simp [weight_two]
    · rw [H_edist_inr_inr hab i j, K_edist_inr_inr' n i j]
      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, if_false,
        Sum.inr_ne_inl, Sum.inl_ne_inr]
      by_cases hij : i = j
      · by_cases h1 : i = a ∧ j = b
        · exact absurd (h1.1.symm.trans (hij.trans h1.2)) hab
        · by_cases h2 : i = b ∧ j = a
          · exact absurd ((h2.1.symm.trans (hij.trans h2.2)).symm) hab
          · rw [if_pos hij, if_neg h1, if_neg h2]
            simp [hij, weight_zero]
      · by_cases h1 : i = a ∧ j = b
        · by_cases h2 : i = b ∧ j = a
          · exact absurd (h1.1.symm.trans h2.1) hab
          · rw [if_neg hij, if_pos (Or.inl h1), if_neg h2, if_pos h1]
            simp [hij, h1, hab, weight_two, weight_three]; norm_num
        · by_cases h2 : i = b ∧ j = a
          · rw [if_neg hij, if_pos (Or.inr h2), if_neg h1, if_pos h2]
            simp [hij, h2, (show b ≠ a from fun h => hab h.symm), weight_two, weight_three]; norm_num
          · rw [if_neg hij, if_neg (fun h => h.elim h1 h2), if_neg h1, if_neg h2]
            simp [hij, h1, h2, hab, weight_three]
  calc closeness (H n a b)
      = ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
          (weight ((K n).edist u v) +
           ((if u = Sum.inl a ∧ v = Sum.inr b then (1/4 : ℚ) else 0) +
            (if u = Sum.inr b ∧ v = Sum.inl a then (1/4 : ℚ) else 0) +
            (if u = Sum.inr a ∧ v = Sum.inr b then (1/8 : ℚ) else 0) +
            (if u = Sum.inr b ∧ v = Sum.inr a then (1/8 : ℚ) else 0))) := by
        simp only [closeness]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hdiff u v
    _ = closeness (K n) + (3/4 : ℚ) := by
        simp only [closeness, Finset.sum_add_distrib]
        rw [sum_delta_pair (Sum.inl a) (Sum.inr b) (by simp [hab]),
            sum_delta_pair (Sum.inr b) (Sum.inl a) (by simp [hab]),
            sum_delta_pair (Sum.inr a) (Sum.inr b) (fun h => hab (Sum.inr.inj h)),
            sum_delta_pair (Sum.inr b) (Sum.inr a) (fun h => hab (Sum.inr.inj h).symm)]
        norm_num

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph
variable {n : ℕ}

/-- The graph `K n` with the extra edge between `inr a` and `inr b`. -/
abbrev H2 (n : ℕ) (a b : Fin n) : SimpleGraph (Fin n ⊕ Fin n) :=
  K n ⊔ fromEdgeSet {s(Sum.inr a, Sum.inr b)}

lemma H2_adj {a b : Fin n} (hab : a ≠ b) (x y : Fin n ⊕ Fin n) :
    (H2 n a b).Adj x y ↔ (K n).Adj x y ∨ (x = Sum.inr a ∧ y = Sum.inr b) ∨
      (x = Sum.inr b ∧ y = Sum.inr a) := by
  rw [H2, sup_adj, fromEdgeSet_adj]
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
    · exact Or.inr ⟨by simp, fun h => hab (Sum.inr.inj h)⟩
    · exact Or.inr ⟨by simp [Sym2.eq_swap], fun h => hab (Sum.inr.inj h).symm⟩

lemma H2_edist_inl_inl {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    (H2 n a b).edist (Sum.inl i) (Sum.inl j) = if i = j then 0 else 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    exact edist_eq_one_iff_adj.2 ((H2_adj hab _ _).2 (Or.inl (K_adj_inl_inl hij)))

lemma H2_edist_inl_inr {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    (H2 n a b).edist (Sum.inl i) (Sum.inr j) = if i = j then 1 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    exact edist_eq_one_iff_adj.2 ((H2_adj hab _ _).2 (Or.inl ((K_adj_inl_inr (i := i) (j := j)).2 hij)))
  · rw [if_neg hij]
    have hH : ¬ (H2 n a b).Adj (Sum.inl i) (Sum.inr j) := by
      rw [H2_adj hab]
      simp [K_adj_inl_inr]
      tauto
    refine le_antisymm ?_ (two_le_edist (x := Sum.inl i) (y := Sum.inr j)
      (by simp [Sum.inl.injEq, hij]) hH)
    exact edist_le_two (H := H2 n a b) (y := Sum.inl j)
      ((H2_adj hab _ _).2 (Or.inl (K_adj_inl_inl hij)))
      ((H2_adj hab _ _).2 (Or.inl ((K_adj_inl_inr (i := j) (j := j)).2 rfl)))

lemma H2_edist_inr_inl {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    (H2 n a b).edist (Sum.inr i) (Sum.inl j) = if i = j then 1 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij]
    exact edist_eq_one_iff_adj.2 ((H2_adj hab _ _).2 (Or.inl ((K_adj_inr_inl (i := i) (j := j)).2 hij)))
  · rw [if_neg hij]
    have hH : ¬ (H2 n a b).Adj (Sum.inr i) (Sum.inl j) := by
      rw [H2_adj hab]
      simp [K_adj_inr_inl]
      tauto
    refine le_antisymm ?_ (two_le_edist (x := Sum.inr i) (y := Sum.inl j)
      (by simp [Sum.inr.injEq, Sum.inl.injEq, hij]) hH)
    exact edist_le_two (H := H2 n a b) (y := Sum.inl i)
      ((H2_adj hab _ _).2 (Or.inl ((K_adj_inr_inl (i := i) (j := i)).2 rfl)))
      ((H2_adj hab _ _).2 (Or.inl (K_adj_inl_inl hij)))

lemma H2_edist_inr_inr {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    (H2 n a b).edist (Sum.inr i) (Sum.inr j) =
      if i = j then 0 else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 3 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    by_cases hpair : (i = a ∧ j = b) ∨ (i = b ∧ j = a)
    · rw [if_pos hpair]
      refine edist_eq_one_iff_adj.2 ?_
      rw [H2_adj hab]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rw [if_neg hpair]
      have hH : ¬ (H2 n a b).Adj (Sum.inr i) (Sum.inr j) := by
        rw [H2_adj hab]; simp [K_not_adj_inr_inr]; tauto
      have hgt : 2 < (H2 n a b).edist (Sum.inr i) (Sum.inr j) := by
        rw [two_lt_edist_iff]
        refine ⟨by simp [Sum.inr.injEq, hij], hH, ?_⟩
        rw [← Set.not_nonempty_iff_eq_empty]
        rintro ⟨w, hw⟩
        rw [mem_commonNeighbors] at hw
        obtain ⟨h1, h2⟩ := hw
        rw [H2_adj hab] at h1 h2
        rcases h1 with h1 | ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · cases w with
          | inl k =>
            rw [K_adj_inr_inl] at h1
            rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
            · rw [K_adj_inr_inl] at h2
              exact hij (h1.trans h2.symm)
            · simp at h2b
            · simp at h2b
          | inr k => exact K_not_adj_inr_inr h1
        · rw [Sum.inr.injEq] at h1a
          rw [h1b] at h2
          rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact K_not_adj_inr_inr h2
          · rw [Sum.inr.injEq] at h2a
            exact hij (h1a.trans h2a.symm)
          · rw [Sum.inr.injEq] at h2b
            exact hab h2b.symm
        · rw [Sum.inr.injEq] at h1a
          rw [h1b] at h2
          rcases h2 with h2 | ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
          · exact K_not_adj_inr_inr h2
          · rw [Sum.inr.injEq] at h2b
            exact hab h2b
          · rw [Sum.inr.injEq] at h2a
            exact hij (h1a.trans h2a.symm)
      refine le_antisymm ?_ (by rw [show (3:ℕ∞) = 2+1 by norm_num]; exact Order.add_one_le_of_lt hgt)
      exact edist_le_three (H := H2 n a b)
        ((H2_adj hab _ _).2 (Or.inl ((K_adj_inr_inl (i := i) (j := i)).2 rfl)))
        ((H2_adj hab _ _).2 (Or.inl (K_adj_inl_inl hij)))
        ((H2_adj hab _ _).2 (Or.inl ((K_adj_inl_inr (i := j) (j := j)).2 rfl)))

set_option maxHeartbeats 1000000 in
lemma closeness_H2 {a b : Fin n} (hab : a ≠ b) :
    closeness (H2 n a b) = closeness (K n) + (3/4 : ℚ) := by
  have hdiff : ∀ u v : Fin n ⊕ Fin n,
      weight ((H2 n a b).edist u v) = weight ((K n).edist u v) +
        ((if u = Sum.inr a ∧ v = Sum.inr b then (3/8 : ℚ) else 0) +
         (if u = Sum.inr b ∧ v = Sum.inr a then (3/8 : ℚ) else 0)) := by
    intro u v
    rcases u with i | i <;> rcases v with j | j
    · rw [H2_edist_inl_inl hab i j, K_edist_inl_inl' n i j]
      by_cases hij : i = j <;> simp [hij, weight_zero, weight_one]
    · rw [H2_edist_inl_inr hab i j, K_edist_inl_inr' n i j]
      by_cases hij : i = j <;> simp [hij, weight_one, weight_two]
    · rw [H2_edist_inr_inl hab i j, K_edist_inr_inl' n i j]
      by_cases hij : i = j <;> simp [hij, weight_one, weight_two]
    · rw [H2_edist_inr_inr hab i j, K_edist_inr_inr' n i j]
      simp only [Sum.inr.injEq, reduceCtorEq, false_and, if_false, Sum.inr_ne_inl, Sum.inl_ne_inr]
      by_cases hij : i = j
      · by_cases h1 : i = a ∧ j = b
        · exact absurd (h1.1.symm.trans (hij.trans h1.2)) hab
        · by_cases h2 : i = b ∧ j = a
          · exact absurd ((h2.1.symm.trans (hij.trans h2.2)).symm) hab
          · rw [if_pos hij, if_neg h1, if_neg h2]
            simp [hij, weight_zero]
      · by_cases h1 : i = a ∧ j = b
        · by_cases h2 : i = b ∧ j = a
          · exact absurd (h1.1.symm.trans h2.1) hab
          · rw [if_neg hij, if_pos (Or.inl h1), if_neg h2, if_pos h1]
            simp [hij, h1, hab, weight_one, weight_three]; norm_num
        · by_cases h2 : i = b ∧ j = a
          · rw [if_neg hij, if_pos (Or.inr h2), if_neg h1, if_pos h2]
            simp [hij, h2, (show b ≠ a from fun h => hab h.symm), weight_one, weight_three]; norm_num
          · rw [if_neg hij, if_neg (fun h => h.elim h1 h2), if_neg h1, if_neg h2]
            simp [hij, h1, h2, weight_three]
  calc closeness (H2 n a b)
      = ∑ u : Fin n ⊕ Fin n, ∑ v ∈ Finset.univ.erase u,
          (weight ((K n).edist u v) +
           ((if u = Sum.inr a ∧ v = Sum.inr b then (3/8 : ℚ) else 0) +
            (if u = Sum.inr b ∧ v = Sum.inr a then (3/8 : ℚ) else 0))) := by
        simp only [closeness]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hdiff u v
    _ = closeness (K n) + (3/4 : ℚ) := by
        simp only [closeness, Finset.sum_add_distrib]
        rw [sum_delta_pair (Sum.inr a) (Sum.inr b) (fun h => hab (Sum.inr.inj h)),
            sum_delta_pair (Sum.inr b) (Sum.inr a) (fun h => hab (Sum.inr.inj h).symm)]
        norm_num

end Dangalchev2026

open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) (hn : 2 ≤ n) :
    additional (compPrism (⊤ : SimpleGraph (Fin n))) =
      (((9 * (n : ℚ) ^ 2 - n + 6) / 8 : ℚ) : WithBot ℚ) := by
  have hC : closeness (Dangalchev2026.K n) = (9 * (n : ℚ) ^ 2 - n) / 8 := thm3 n
  rw [additional]
  have hconst : ∀ e ∈ (Dangalchev2026.K n)ᶜ.edgeFinset,
      ((closeness (Dangalchev2026.K n ⊔ fromEdgeSet {e}) : ℚ) : WithBot ℚ) =
      (((9 * (n : ℚ) ^ 2 - n) / 8 + 3 / 4 : ℚ) : WithBot ℚ) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, compl_adj] at he
      obtain ⟨huv, hnon⟩ := he
      rcases u with i | i <;> rcases v with j | j
      · exfalso
        by_cases hij : i = j
        · exact huv (by simp [hij])
        · exact hnon (Dangalchev2026.K_adj_inl_inl hij)
      · have hij : i ≠ j := by
          rintro rfl
          exact hnon ((Dangalchev2026.K_adj_inl_inr (i := i) (j := i)).2 rfl)
        rw [Dangalchev2026.closeness_H_cross hij, hC]
      · have hij : i ≠ j := by
          rintro rfl
          exact hnon ((Dangalchev2026.K_adj_inr_inl (i := i) (j := i)).2 rfl)
        rw [Sym2.eq_swap]
        rw [Dangalchev2026.closeness_H_cross (show j ≠ i from fun h => hij h.symm), hC]
      · have hij : i ≠ j := fun h => huv (by rw [h])
        rw [Dangalchev2026.closeness_H2 hij, hC]
  have hne : (Dangalchev2026.K n)ᶜ.edgeFinset.Nonempty := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    refine ⟨s(Sum.inr i0, Sum.inr i1), ?_⟩
    rw [mem_edgeFinset, mem_edgeSet, compl_adj]
    exact ⟨by simp [h01], Dangalchev2026.K_not_adj_inr_inr⟩
  rw [Finset.sup_congr rfl hconst, Finset.sup_const hne]
  congr 1
  push_cast
  ring
