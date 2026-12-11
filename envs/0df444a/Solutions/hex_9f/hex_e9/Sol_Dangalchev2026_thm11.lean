-- Prove2me | solution 1 for Dangalchev2026.thm11
-- status  : ACCEPTED   (prove)
-- author  : @koehnef
-- created : 2026-12-11T13:52:57.099137+00:00
-- url     : https://prove2.me/submissions/ddbdf943-1b17-4f93-9ca7-b64edbcf3bbc

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_5f.hex_13.Thm_Dangalchev2026_thm9
import Mathlib

namespace Dangalchev2026
open SimpleGraph

variable {n : ℕ}

lemma weight_zero : weight (0 : ℕ∞) = 1 := by norm_num [weight]
lemma weight_one : weight 1 = (1/2 : ℚ) := by norm_num [weight]
lemma weight_two : weight 2 = (1/4 : ℚ) := by norm_num [weight]
lemma weight_three : weight 3 = (1/8 : ℚ) := by norm_num [weight]

lemma edist_le_two {V : Type*} {H : SimpleGraph V} {x y z : V} (h1 : H.Adj x y) (h2 : H.Adj y z) :
    H.edist x z ≤ 2 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 .nil))).trans (by simp)

lemma edist_le_three {V : Type*} {H : SimpleGraph V} {x y z w : V}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj z w) : H.edist x w ≤ 3 :=
  (edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))).trans (by simp)

lemma two_le_edist {V : Type*} {H : SimpleGraph V} {x y : V} (hne : x ≠ y) (hadj : ¬ H.Adj x y) :
    2 ≤ H.edist x y := by
  by_contra h
  rw [not_le] at h
  lift H.edist x y to ℕ using h.ne_top with k hk
  have : k < 2 := by exact_mod_cast h
  interval_cases k
  · exact hne (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact hadj (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm)

abbrev PG (n : ℕ) : SimpleGraph (Fin n) := pathGraph n
abbrev GG (n : ℕ) : SimpleGraph (Fin n ⊕ Fin n) := compPrism (pathGraph n)

lemma GG_adj_inl_inl {i j : Fin n} :
    (GG n).Adj (Sum.inl i) (Sum.inl j) ↔ (PG n).Adj i j := by
  simp [GG, PG, compPrism, prismAdj]

lemma GG_adj_inl_inr {i j : Fin n} :
    (GG n).Adj (Sum.inl i) (Sum.inr j) ↔ i = j := by
  simp [GG, compPrism, prismAdj]

lemma GG_adj_inr_inl {i j : Fin n} :
    (GG n).Adj (Sum.inr i) (Sum.inl j) ↔ i = j := by
  simp [GG, compPrism, prismAdj]

lemma GG_adj_inr_inr {i j : Fin n} :
    (GG n).Adj (Sum.inr i) (Sum.inr j) ↔ (PG n)ᶜ.Adj i j := by
  simp [GG, PG, compPrism, prismAdj]

def ldist (i j : Fin n) : ℕ := Nat.dist i.val j.val

lemma ldist_comm (i j : Fin n) : ldist i j = ldist j i := Nat.dist_comm _ _

lemma ldist_eq_one_iff_adj {i j : Fin n} : ldist i j = 1 ↔ (PG n).Adj i j := by
  rw [pathGraph_adj]
  unfold ldist Nat.dist
  omega

lemma ldist_eq_zero_iff {i j : Fin n} : ldist i j = 0 ↔ i = j := by
  unfold ldist Nat.dist
  constructor
  · intro h
    apply Fin.ext
    omega
  · rintro rfl
    simp

lemma ldist_eq_two {i j : Fin n} (h : ldist i j = 2) : i ≠ j := by
  intro hij
  subst hij
  simp [ldist] at h

lemma ldist_pos {i j : Fin n} (h : i ≠ j) : 0 < ldist i j := by
  rw [Nat.pos_iff_ne_zero]
  intro hz
  exact h (ldist_eq_zero_iff.mp hz)

lemma ldist_eq_two_iff_between {i j : Fin n} :
    ldist i j = 2 ↔ i ≠ j ∧ ¬ (PG n).Adj i j ∧ ∃ k, (PG n).Adj i k ∧ (PG n).Adj k j := by
  constructor
  · intro h
    have hij : i ≠ j := ldist_eq_two h
    have hnadj : ¬ (PG n).Adj i j := by
      intro ha
      have := ldist_eq_one_iff_adj.mpr ha
      omega
    unfold ldist at h
    have hi := i.isLt
    have hj := j.isLt
    have hval : i.val ≠ j.val := by intro hv; exact hij (Fin.ext hv)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hlt
    · have hji : j.val = i.val + 2 := by
        unfold Nat.dist at h; omega
      refine ⟨hij, hnadj, ⟨i.val + 1, by omega⟩, ?_, ?_⟩
      · rw [show PG n = pathGraph n from rfl, pathGraph_adj]
        simp <;> omega
      · rw [show PG n = pathGraph n from rfl, pathGraph_adj]
        simp <;> omega
    · have hij' : i.val = j.val + 2 := by
        unfold Nat.dist at h; omega
      refine ⟨hij, hnadj, ⟨j.val + 1, by omega⟩, ?_, ?_⟩
      · rw [show PG n = pathGraph n from rfl, pathGraph_adj]
        simp <;> omega
      · rw [show PG n = pathGraph n from rfl, pathGraph_adj]
        simp <;> omega
  · rintro ⟨hij, hnadj, k, hik, hkj⟩
    have h1 : ldist i k = 1 := ldist_eq_one_iff_adj.mpr hik
    have h2 : ldist k j = 1 := ldist_eq_one_iff_adj.mpr hkj
    have hpos := ldist_pos hij
    unfold ldist Nat.dist at h1 h2 ⊢
    omega

lemma ldist_eq_zero_of_not_pos {i j : Fin n} (h : ¬ 0 < ldist i j) : i = j := by
  rw [not_lt, Nat.le_zero] at h
  exact ldist_eq_zero_iff.mp h

lemma compl_adj_of_two_le_ldist {i j : Fin n} (h : 2 ≤ ldist i j) : (PG n)ᶜ.Adj i j := by
  rw [compl_adj]
  constructor
  · intro hij
    subst hij
    simp [ldist] at h
  · intro ha
    have := ldist_eq_one_iff_adj.mpr ha
    omega

lemma two_le_ldist_of_compl_adj {i j : Fin n} (h : (PG n)ᶜ.Adj i j) : 2 ≤ ldist i j := by
  rw [compl_adj] at h
  have hpos := ldist_pos h.1
  by_contra hlt
  rw [not_le] at hlt
  have : ldist i j = 1 := by omega
  exact h.2 (ldist_eq_one_iff_adj.mp this)

/-! ### Distance table for the path prism -/

lemma edist_inl_inr (i j : Fin n) :
    (GG n).edist (Sum.inl i) (Sum.inr j) = if i = j then 1 else 2 := by
  by_cases hij : i = j
  · rw [if_pos hij, hij]
    exact edist_eq_one_iff_adj.mpr ((GG_adj_inl_inr).mpr rfl)
  · rw [if_neg hij]
    have hnot : ¬ (GG n).Adj (Sum.inl i) (Sum.inr j) := by
      rw [GG_adj_inl_inr]; exact hij
    refine le_antisymm ?_ (two_le_edist (by simp [hij]) hnot)
    by_cases hp : (PG n).Adj i j
    · exact edist_le_two (y := Sum.inl j)
        ((GG_adj_inl_inl).mpr hp) ((GG_adj_inl_inr).mpr rfl)
    · have hcomp : (PG n)ᶜ.Adj i j := by
        rw [compl_adj]; exact ⟨hij, hp⟩
      exact edist_le_two (y := Sum.inr i)
        ((GG_adj_inl_inr).mpr rfl) ((GG_adj_inr_inr).mpr hcomp)

lemma edist_inr_inl (i j : Fin n) :
    (GG n).edist (Sum.inr i) (Sum.inl j) = if i = j then 1 else 2 := by
  rw [SimpleGraph.edist_comm]
  simpa [eq_comm] using edist_inl_inr (n := n) j i

lemma edist_inl_inr_le_two (i j : Fin n) : (GG n).edist (Sum.inl i) (Sum.inr j) ≤ 2 := by
  rw [edist_inl_inr]; split_ifs <;> norm_num

lemma edist_inr_inl_le_two (i j : Fin n) : (GG n).edist (Sum.inr i) (Sum.inl j) ≤ 2 := by
  rw [edist_inr_inl]; split_ifs <;> norm_num

lemma edist_inl_inl (i j : Fin n) :
    (GG n).edist (Sum.inl i) (Sum.inl j) =
      if i = j then 0 else if ldist i j = 1 then 1 else if ldist i j = 2 then 2 else 3 := by
  by_cases hij : i = j
  · rw [if_pos hij, hij]; simp
  · rw [if_neg hij]
    by_cases h1 : ldist i j = 1
    · rw [if_pos h1]
      exact edist_eq_one_iff_adj.mpr ((GG_adj_inl_inl).mpr (ldist_eq_one_iff_adj.mp h1))
    · rw [if_neg h1]
      by_cases h2 : ldist i j = 2
      · rw [if_pos h2]
        obtain ⟨hne, hnadj, k, hik, hkj⟩ := ldist_eq_two_iff_between.mp h2
        have hnot : ¬ (GG n).Adj (Sum.inl i) (Sum.inl j) := by
          rw [GG_adj_inl_inl]; exact hnadj
        refine le_antisymm ?_ (two_le_edist (by simp [hij]) hnot)
        exact edist_le_two (y := Sum.inl k)
          ((GG_adj_inl_inl).mpr hik) ((GG_adj_inl_inl).mpr hkj)
      · rw [if_neg h2]
        have hge : 3 ≤ ldist i j := by
          have hpos := ldist_pos hij
          omega
        have hnadj : ¬ (PG n).Adj i j := by
          intro ha
          have := ldist_eq_one_iff_adj.mpr ha
          omega
        have hcomp : (PG n)ᶜ.Adj i j := compl_adj_of_two_le_ldist (by omega)
        have hupper : (GG n).edist (Sum.inl i) (Sum.inl j) ≤ 3 :=
          edist_le_three
            ((GG_adj_inl_inr).mpr rfl)
            ((GG_adj_inr_inr).mpr hcomp)
            ((GG_adj_inr_inl).mpr rfl)
        have hnot : ¬ (GG n).Adj (Sum.inl i) (Sum.inl j) := by
          rw [GG_adj_inl_inl]; exact hnadj
        have hgt : 2 < (GG n).edist (Sum.inl i) (Sum.inl j) := by
          rw [two_lt_edist_iff]
          refine ⟨by simp [hij], hnot, ?_⟩
          rw [← Set.not_nonempty_iff_eq_empty]
          rintro ⟨w, hw⟩
          rw [mem_commonNeighbors] at hw
          obtain ⟨hwi, hwj⟩ := hw
          cases w with
          | inl k =>
              rw [GG_adj_inl_inl] at hwi hwj
              have hik : ldist i k = 1 := ldist_eq_one_iff_adj.mpr hwi
              have hjk : ldist j k = 1 := ldist_eq_one_iff_adj.mpr hwj
              unfold ldist Nat.dist at hik hjk hge
              omega
          | inr k =>
              rw [GG_adj_inl_inr] at hwi hwj
              exact hij (hwi.trans hwj.symm)
        refine le_antisymm hupper ?_
        rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
        exact Order.add_one_le_of_lt hgt

lemma edist_inl_inl_le_three (i j : Fin n) :
    (GG n).edist (Sum.inl i) (Sum.inl j) ≤ 3 := by
  rw [edist_inl_inl]; split_ifs <;> norm_num

lemma edist_inr_inr_le_two (hn : 5 ≤ n) (i j : Fin n) :
    (GG n).edist (Sum.inr i) (Sum.inr j) ≤ 2 := by
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hp : (PG n).Adj i j
    · have hlt_or : i.val < j.val ∨ j.val < i.val := by
        rw [pathGraph_adj] at hp
        omega
      rcases hlt_or with hlt | hlt
      · -- i < j, adjacent
        have hji : j.val = i.val + 1 := by
          rw [pathGraph_adj] at hp; omega
        rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · -- i = 0, j = 1
          have h3 : 3 < n := by omega
          let k : Fin n := ⟨3, h3⟩
          have hik : (PG n)ᶜ.Adj i k := by
            apply compl_adj_of_two_le_ldist
            dsimp only [k]
            simp only [ldist, Nat.dist]
            omega
          have hjk : (PG n)ᶜ.Adj j k := by
            apply compl_adj_of_two_le_ldist
            dsimp only [k]
            simp only [ldist, Nat.dist]
            omega
          exact edist_le_two (y := Sum.inr k)
            ((GG_adj_inr_inr).mpr hik) ((GG_adj_inr_inr).mpr hjk.symm)
        · rcases Nat.lt_or_ge i.val 2 with hi1 | hi2
          · -- i = 1, j = 2
            have h4 : 4 < n := by omega
            let k : Fin n := ⟨4, h4⟩
            have hik : (PG n)ᶜ.Adj i k := by
              apply compl_adj_of_two_le_ldist
              dsimp only [k]
              simp only [ldist, Nat.dist]
              omega
            have hjk : (PG n)ᶜ.Adj j k := by
              apply compl_adj_of_two_le_ldist
              dsimp only [k]
              simp only [ldist, Nat.dist]
              omega
            exact edist_le_two (y := Sum.inr k)
              ((GG_adj_inr_inr).mpr hik) ((GG_adj_inr_inr).mpr hjk.symm)
          · -- i ≥ 2, choose k = i - 2
            let k : Fin n := ⟨i.val - 2, by omega⟩
            have hik : (PG n)ᶜ.Adj i k := by
              apply compl_adj_of_two_le_ldist
              dsimp only [k]
              simp only [ldist, Nat.dist]
              omega
            have hjk : (PG n)ᶜ.Adj j k := by
              apply compl_adj_of_two_le_ldist
              dsimp only [k]
              simp only [ldist, Nat.dist]
              omega
            exact edist_le_two (y := Sum.inr k)
              ((GG_adj_inr_inr).mpr hik) ((GG_adj_inr_inr).mpr hjk.symm)
      · -- j < i, use commutativity
        rw [SimpleGraph.edist_comm]
        -- now goal edist (inr j) (inr i) ≤ 2; same argument with swapped
        have hji : i.val = j.val + 1 := by
          rw [pathGraph_adj] at hp; omega
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · have h3 : 3 < n := by omega
          let k : Fin n := ⟨3, h3⟩
          have hik : (PG n)ᶜ.Adj j k := by
            apply compl_adj_of_two_le_ldist
            dsimp only [k]
            simp only [ldist, Nat.dist]
            omega
          have hjk : (PG n)ᶜ.Adj i k := by
            apply compl_adj_of_two_le_ldist
            dsimp only [k]
            simp only [ldist, Nat.dist]
            omega
          exact edist_le_two (y := Sum.inr k)
            ((GG_adj_inr_inr).mpr hik) ((GG_adj_inr_inr).mpr hjk.symm)
        · rcases Nat.lt_or_ge j.val 2 with hj1 | hj2
          · have h4 : 4 < n := by omega
            let k : Fin n := ⟨4, h4⟩
            have hik : (PG n)ᶜ.Adj j k := by
              apply compl_adj_of_two_le_ldist
              dsimp only [k]
              simp only [ldist, Nat.dist]
              omega
            have hjk : (PG n)ᶜ.Adj i k := by
              apply compl_adj_of_two_le_ldist
              dsimp only [k]
              simp only [ldist, Nat.dist]
              omega
            exact edist_le_two (y := Sum.inr k)
              ((GG_adj_inr_inr).mpr hik) ((GG_adj_inr_inr).mpr hjk.symm)
          · let k : Fin n := ⟨j.val - 2, by omega⟩
            have hik : (PG n)ᶜ.Adj j k := by
              apply compl_adj_of_two_le_ldist
              dsimp only [k]
              simp only [ldist, Nat.dist]
              omega
            have hjk : (PG n)ᶜ.Adj i k := by
              apply compl_adj_of_two_le_ldist
              dsimp only [k]
              simp only [ldist, Nat.dist]
              omega
            exact edist_le_two (y := Sum.inr k)
              ((GG_adj_inr_inr).mpr hik) ((GG_adj_inr_inr).mpr hjk.symm)
    · -- not adjacent, so complement adjacent
      have hcomp : (PG n)ᶜ.Adj i j := by
        rw [compl_adj]; exact ⟨hij, hp⟩
      rw [edist_eq_one_iff_adj.mpr ((GG_adj_inr_inr).mpr hcomp)]
      norm_num

end Dangalchev2026

namespace Dangalchev2026
open SimpleGraph

variable {V : Type*}

/-- Add the edge `x—y` to `H`. -/
abbrev Aug (H : SimpleGraph V) (x y : V) : SimpleGraph V :=
  H ⊔ fromEdgeSet {s(x, y)}

lemma aug_adj {H : SimpleGraph V} {x y : V} (hxy : x ≠ y) (u v : V) :
    (Aug H x y).Adj u v ↔ H.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  rw [Aug, sup_adj, fromEdgeSet_adj]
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
    · exact Or.inr ⟨by simp, hxy⟩
    · refine Or.inr ⟨?_, Ne.symm hxy⟩
      rw [Sym2.eq_swap]
      simp

lemma aug_edist_le_old {H : SimpleGraph V} (x y u v : V) :
    (Aug H x y).edist u v ≤ H.edist u v :=
  edist_anti le_sup_left

lemma edist_eq_one_or_two_or_three {d : ℕ∞} (hle : d ≤ 3) (hne : d ≠ 0) :
    d = 1 ∨ d = 2 ∨ d = 3 := by
  have htop : d ≠ ⊤ := by intro h; rw [h] at hle; simp at hle
  lift d to ℕ using htop with k hk
  have hk3 : k ≤ 3 := by exact_mod_cast hle
  have hk0 : k ≠ 0 := by intro h; apply hne; simp [hk, h]
  interval_cases k <;> simp_all

lemma aug_edist_eq_of_old_one {H : SimpleGraph V} {x y u v : V} (hxy : x ≠ y)
    (h : H.edist u v = 1) : (Aug H x y).edist u v = 1 := by
  rw [edist_eq_one_iff_adj] at h ⊢
  exact (aug_adj hxy u v).mpr (Or.inl h)

lemma aug_edist_eq_of_old_two {H : SimpleGraph V} {x y u v : V} (hxy : x ≠ y)
    (h : H.edist u v = 2) (hnot : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) :
    (Aug H x y).edist u v = 2 := by
  obtain ⟨hne, hnadj, w, hw⟩ := edist_eq_two_iff.mp h
  rw [mem_commonNeighbors] at hw
  refine edist_eq_two_iff.mpr ⟨hne, ?_, ⟨w, ?_⟩⟩
  · intro ha
    rcases (aug_adj hxy u v).mp ha with h' | h'
    · exact hnadj h'
    · exact hnot h'
  · rw [mem_commonNeighbors]
    exact ⟨(aug_adj hxy u w).mpr (Or.inl hw.1),
      (aug_adj hxy v w).mpr (Or.inl hw.2)⟩

lemma aug_edist_eq_of_old_three_away {H : SimpleGraph V} {x y u v : V} (hxy : x ≠ y)
    (h : H.edist u v = 3) (hu : u ≠ x) (hu' : u ≠ y) (hv : v ≠ x) (hv' : v ≠ y) :
    (Aug H x y).edist u v = 3 := by
  have hlt : 2 < H.edist u v := by rw [h]; norm_num
  obtain ⟨hne, hnadj, hcommon⟩ := two_lt_edist_iff.mp hlt
  refine le_antisymm (by simpa [h] using aug_edist_le_old (H := H) x y u v) ?_
  rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
  apply Order.add_one_le_of_lt
  rw [two_lt_edist_iff]
  refine ⟨hne, ?_, ?_⟩
  · intro ha
    rcases (aug_adj hxy u v).mp ha with h' | ⟨hux, _⟩ | ⟨huy, _⟩
    · exact hnadj h'
    · exact hu hux
    · exact hu' huy
  · rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨w, hw⟩
    rw [mem_commonNeighbors] at hw
    have hw1 : H.Adj u w := by
      rcases (aug_adj hxy u w).mp hw.1 with h' | ⟨hux, _⟩ | ⟨huy, _⟩
      · exact h'
      · exact absurd hux hu
      · exact absurd huy hu'
    have hw2 : H.Adj v w := by
      rcases (aug_adj hxy v w).mp hw.2 with h' | ⟨hvx, _⟩ | ⟨hvy, _⟩
      · exact h'
      · exact absurd hvx hv
      · exact absurd hvy hv'
    have hmem : w ∈ H.commonNeighbors u v := by
      rw [mem_commonNeighbors]; exact ⟨hw1, hw2⟩
    rw [hcommon] at hmem
    exact hmem

lemma aug_edist_eq_of_old_three_at_x_no_adj {H : SimpleGraph V} {x y z : V} (hxy : x ≠ y)
    (hzx : z ≠ x) (hzy : z ≠ y) (h : H.edist x z = 3) (hno : ¬ H.Adj y z) :
    (Aug H x y).edist x z = 3 := by
  have hlt : 2 < H.edist x z := by rw [h]; norm_num
  obtain ⟨_, hnadj, hcommon⟩ := two_lt_edist_iff.mp hlt
  refine le_antisymm (by simpa [h] using aug_edist_le_old (H := H) x y x z) ?_
  rw [show (3 : ℕ∞) = 2 + 1 by norm_num]
  apply Order.add_one_le_of_lt
  rw [two_lt_edist_iff]
  refine ⟨Ne.symm hzx, ?_, ?_⟩
  · intro ha
    rcases (aug_adj hxy x z).mp ha with h' | ⟨_, hxz⟩ | ⟨hxy', _⟩
    · exact hnadj h'
    · exact hzy hxz
    · exact hxy hxy'
  · rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨w, hw⟩
    rw [mem_commonNeighbors] at hw
    rcases eq_or_ne w x with rfl | hwx
    · exact (Aug H _ y).loopless.irrefl _ hw.1
    rcases eq_or_ne w y with rfl | hwy
    · have hzy' : H.Adj z w := by
        rcases (aug_adj hxy z w).mp hw.2 with h' | ⟨hzx', _⟩ | ⟨hzw, _⟩
        · exact h'
        · exact absurd hzx' hzx
        · exact absurd hzw hzy
      exact hno hzy'.symm
    have hw1 : H.Adj x w := by
      rcases (aug_adj hxy x w).mp hw.1 with h' | ⟨_, hxw⟩ | ⟨hxy', _⟩
      · exact h'
      · exact absurd hxw hwy
      · exact absurd hxy' hxy
    have hw2 : H.Adj z w := by
      rcases (aug_adj hxy z w).mp hw.2 with h' | ⟨hzx', _⟩ | ⟨hzy', _⟩
      · exact h'
      · exact absurd hzx' hzx
      · exact absurd hzy' hzy
    have hmem : w ∈ H.commonNeighbors x z := by
      rw [mem_commonNeighbors]; exact ⟨hw1, hw2⟩
    rw [hcommon] at hmem
    exact hmem

lemma aug_edist_eq_of_old_three_at_x_adj {H : SimpleGraph V} {x y z : V} (hxy : x ≠ y)
    (hzx : z ≠ x) (hzy : z ≠ y) (h : H.edist x z = 3) (hyz : H.Adj y z) :
    (Aug H x y).edist x z = 2 := by
  have hlt : 2 < H.edist x z := by rw [h]; norm_num
  obtain ⟨_, hnadj, _⟩ := two_lt_edist_iff.mp hlt
  have hupper : (Aug H x y).edist x z ≤ 2 :=
    edist_le_two (y := y) ((aug_adj hxy x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      ((aug_adj hxy y z).mpr (Or.inl hyz))
  have hnot : ¬ (Aug H x y).Adj x z := by
    intro ha
    rcases (aug_adj hxy x z).mp ha with h' | ⟨_, hxz⟩ | ⟨hxy', _⟩
    · exact hnadj h'
    · exact hzy hxz
    · exact hxy hxy'
  exact le_antisymm hupper (two_le_edist (Ne.symm hzx) hnot)

/-- Exact distance from `x` after adding `x—y`, in terms of the old distance and one adjacency. -/
lemma aug_edist_at_x {H : SimpleGraph V} [DecidableRel H.Adj] {x y z : V} (hxy : x ≠ y)
    (hzx : z ≠ x) (hzy : z ≠ y) (hle : H.edist x z ≤ 3) :
    (Aug H x y).edist x z =
      if H.edist x z = 3 ∧ H.Adj y z then 2 else H.edist x z := by
  have hne0 : H.edist x z ≠ 0 := fun h0 => hzx (edist_eq_zero_iff.mp h0).symm
  rcases edist_eq_one_or_two_or_three hle hne0 with h1 | h2 | h3
  · rw [if_neg (by rw [h1]; simp)]
    rw [h1]
    exact aug_edist_eq_of_old_one hxy h1
  · rw [if_neg (by rw [h2]; simp)]
    rw [h2]
    exact aug_edist_eq_of_old_two hxy h2 (by
      rintro (⟨_, hxz⟩ | ⟨hxy', _⟩)
      · exact hzy hxz
      · exact hxy hxy')
  · by_cases hyz : H.Adj y z
    · rw [if_pos ⟨h3, hyz⟩]
      exact aug_edist_eq_of_old_three_at_x_adj hxy hzx hzy h3 hyz
    · rw [if_neg (by intro hcon; exact hyz hcon.2)]
      rw [h3]
      exact aug_edist_eq_of_old_three_at_x_no_adj hxy hzx hzy h3 hyz


end Dangalchev2026

namespace Dangalchev2026
variable {n : ℕ}
open SimpleGraph

/-! ### Left neighbours in the path prism -/

/-- The left neighbours of a vertex of the path prism. -/
def leftNbrs (x : Fin n ⊕ Fin n) : Finset (Fin n ⊕ Fin n) :=
  match x with
  | Sum.inl i => (Finset.univ.filter (fun k : Fin n => (PG n).Adj k i)).image Sum.inl
  | Sum.inr i => {Sum.inl i}

lemma card_filter_path_adj_le_two (i : Fin n) :
    (Finset.univ.filter (fun k : Fin n => (PG n).Adj k i)).card ≤ 2 := by
  let s : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => (PG n).Adj k i)
  have hcard : s.card = (s.image Fin.val).card :=
    (Finset.card_image_of_injective s Fin.val_injective).symm
  have hle : (s.image Fin.val).card ≤ 2 := by
    calc (s.image Fin.val).card ≤ ({(i.val - 1), (i.val + 1)} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨k, hk, rfl⟩ := hx
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rw [pathGraph_adj] at hk
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
      _ ≤ 2 := Finset.card_le_two
  rw [hcard]
  exact hle

lemma card_leftNbrs_le_two (x : Fin n ⊕ Fin n) : (leftNbrs x).card ≤ 2 := by
  rcases x with i | i
  · dsimp only [leftNbrs]
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    exact card_filter_path_adj_le_two i
  · dsimp only [leftNbrs]
    simp

lemma mem_leftNbrs {x z : Fin n ⊕ Fin n} :
    z ∈ leftNbrs x ↔ ∃ i : Fin n, z = Sum.inl i ∧ (GG n).Adj z x := by
  rcases x with i | i <;> rcases z with k | k
  · simp only [leftNbrs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hjk⟩
      have hkj : j = k := Sum.inl.inj hjk
      refine ⟨j, ?_, ?_⟩
      · exact congrArg Sum.inl hkj.symm
      · rw [← hkj]
        exact (GG_adj_inl_inl).mpr hj
    · rintro ⟨j, hjk, hadj⟩
      exact ⟨k, (GG_adj_inl_inl).mp hadj, rfl⟩
  · simp [leftNbrs]
  · dsimp only [leftNbrs]
    simp only [Finset.mem_singleton]
    constructor
    · intro hki
      have h : k = i := Sum.inl.inj hki
      exact ⟨k, rfl, (GG_adj_inl_inr).mpr h⟩
    · rintro ⟨j, hz, hadj⟩
      have hkj : k = j := Sum.inl.inj hz
      have hki : k = i := (GG_adj_inl_inr).mp hadj
      rw [hki]
  · simp [leftNbrs]

lemma mem_leftNbrs_inl_iff (x : Fin n ⊕ Fin n) (k : Fin n) :
    (Sum.inl k) ∈ leftNbrs x ↔ (GG n).Adj (Sum.inl k) x := by
  rw [mem_leftNbrs]
  constructor
  · rintro ⟨j, hj, hadj⟩
    simp only [Sum.inl.injEq] at hj
    subst hj
    exact hadj
  · intro hadj
    exact ⟨k, rfl, hadj⟩

lemma edist_eq_three_left (hn : 5 ≤ n) {p q : Fin n ⊕ Fin n}
    (h : (GG n).edist p q = 3) : ∃ i j : Fin n, p = Sum.inl i ∧ q = Sum.inl j := by
  rcases p with i | i <;> rcases q with j | j
  · exact ⟨i, j, rfl, rfl⟩
  · have hle := edist_inl_inr_le_two (n := n) i j
    rw [h] at hle
    norm_num at hle
  · have hle := edist_inr_inl_le_two (n := n) i j
    rw [h] at hle
    norm_num at hle
  · have hle := edist_inr_inr_le_two hn i j
    rw [h] at hle
    norm_num at hle

lemma Aug_comm {V : Type*} {H : SimpleGraph V} (x y : V) : Aug H x y = Aug H y x := by
  simp [Aug, Sym2.eq_swap]

/-- The gain in closeness for the ordered pair `(u,v)` when the edge `x—y` is added. -/
noncomputable def g (x y u v : Fin n ⊕ Fin n) : ℚ :=
  weight ((Aug (GG n) x y).edist u v) - weight ((GG n).edist u v)

lemma g_comm (x y u v : Fin n ⊕ Fin n) : g x y u v = g x y v u := by
  simp only [g, SimpleGraph.edist_comm]

lemma g_eq_zero_of_old_one {x y u v : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (h : (GG n).edist u v = 1) : g x y u v = 0 := by
  simp only [g, aug_edist_eq_of_old_one hxy h, h, weight_one]
  ring

lemma g_eq_zero_of_old_two {x y u v : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (h : (GG n).edist u v = 2) (hnot : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) :
    g x y u v = 0 := by
  simp only [g, aug_edist_eq_of_old_two hxy h hnot, h, weight_two]
  ring

lemma g_eq_zero_of_old_three_away {x y u v : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (h : (GG n).edist u v = 3) (hu : u ≠ x) (hu' : u ≠ y) (hv : v ≠ x) (hv' : v ≠ y) :
    g x y u v = 0 := by
  simp only [g, aug_edist_eq_of_old_three_away hxy h hu hu' hv hv', h, weight_three]
  ring

lemma g_at_x {x y z : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (hzx : z ≠ x) (hzy : z ≠ y) (hle : (GG n).edist x z ≤ 3) :
    g x y x z = if (GG n).edist x z = 3 ∧ (GG n).Adj y z then 1/8 else 0 := by
  simp only [g]
  rw [aug_edist_at_x hxy hzx hzy hle]
  split_ifs with hcond
  · rw [hcond.1, weight_two, weight_three]
    norm_num
  · ring

lemma g_added_le {x y : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (h : (GG n).edist x y = 2 ∨ (GG n).edist x y = 3) :
    g x y x y ≤ 3/8 := by
  have hnew : (Aug (GG n) x y).edist x y = 1 :=
    edist_eq_one_iff_adj.mpr ((aug_adj hxy x y).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [g, hnew, weight_one]
  rcases h with h2 | h3
  · rw [h2, weight_two]; norm_num
  · rw [h3, weight_three]; norm_num

lemma edist_le_three_all (hn : 5 ≤ n) (p q : Fin n ⊕ Fin n) :
    (GG n).edist p q ≤ 3 := by
  rcases p with i | i <;> rcases q with j | j
  · exact edist_inl_inl_le_three i j
  · exact le_trans (edist_inl_inr_le_two i j) (by norm_num)
  · exact le_trans (edist_inr_inl_le_two i j) (by norm_num)
  · exact le_trans (edist_inr_inr_le_two hn i j) (by norm_num)

lemma not_mem_leftNbrs_self (x : Fin n ⊕ Fin n) : x ∉ leftNbrs x := by
  intro h
  rw [mem_leftNbrs] at h
  obtain ⟨i, hx, hadj⟩ := h
  subst hx
  exact (GG n).loopless.irrefl _ hadj

lemma not_mem_leftNbrs_of_not_adj {x y : Fin n ⊕ Fin n}
    (h : ¬ (GG n).Adj x y) : x ∉ leftNbrs y := by
  intro hmem
  rw [mem_leftNbrs] at hmem
  obtain ⟨i, hx, hadj⟩ := hmem
  exact h hadj

lemma weight_le_of_two_le {d : ℕ∞} (h : 2 ≤ d) : weight d ≤ 1/4 := by
  cases d with
  | top => simp [weight]
  | coe k =>
      have hk : 2 ≤ k := by exact_mod_cast h
      rw [weight]
      simp only [ENat.coe_ne_top, if_false]
      have hpow : (2 : ℚ) ^ 2 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      have h4 : (4 : ℚ) ≤ 2 ^ k := by
        have := hpow
        norm_num at this
        exact this
      calc (1/2 : ℚ) ^ k = 1 / (2 : ℚ) ^ k := by rw [one_div, inv_pow, one_div]
        _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4

lemma if_nonneg (p : Prop) [Decidable p] {c : ℚ} (hc : 0 ≤ c) :
    0 ≤ (if p then c else 0) := by split_ifs <;> linarith

noncomputable def gainBound (x y u v : Fin n ⊕ Fin n) : ℚ :=
  (if u = x ∧ v = y then 3/8 else 0) +
  (if u = y ∧ v = x then 3/8 else 0) +
  (if u = x ∧ v ∈ leftNbrs y then 1/8 else 0) +
  (if v = x ∧ u ∈ leftNbrs y then 1/8 else 0) +
  (if u = y ∧ v ∈ leftNbrs x then 1/8 else 0) +
  (if v = y ∧ u ∈ leftNbrs x then 1/8 else 0)

lemma g_pointwise_le (hn : 5 ≤ n) {x y u v : Fin n ⊕ Fin n}
    (hxy : x ≠ y) (hnon : ¬ (GG n).Adj x y)
    (hadd : (GG n).edist x y = 2 ∨ (GG n).edist x y = 3) (huv : u ≠ v) :
    g x y u v ≤ gainBound x y u v := by
  by_cases hux : u = x
  · subst u
    by_cases hvy : v = y
    · subst v
      have hg : g x y x y ≤ 3/8 := g_added_le hxy hadd
      have hB : gainBound x y x y = 3/8 := by
        unfold gainBound
        simp [hxy, not_mem_leftNbrs_self,
          not_mem_leftNbrs_of_not_adj hnon,
          not_mem_leftNbrs_of_not_adj (fun h => hnon h.symm)]
      rw [hB]
      exact hg
    · have hvx : v ≠ x := by intro h; exact huv (by rw [h])
      have hle := edist_le_three_all hn x v
      have hg_at := g_at_x (x := x) (y := y) (z := v) hxy hvx hvy hle
      by_cases hcond : (GG n).edist x v = 3 ∧ (GG n).Adj y v
      · have hg : g x y x v = 1/8 := by rw [hg_at, if_pos hcond]
        have hmem : v ∈ leftNbrs y := by
          obtain ⟨i, j, hxi, hvj⟩ := edist_eq_three_left hn hcond.1
          rw [hvj] at hcond ⊢
          exact (mem_leftNbrs_inl_iff y j).mpr hcond.2.symm
        have hB : gainBound x y x v = 1/8 := by
          unfold gainBound
          simp [hvy, hvx, hmem, hxy, hxy.symm]
        rw [hB, hg]
      · have hg : g x y x v = 0 := by rw [hg_at, if_neg hcond]
        have hB : 0 ≤ gainBound x y x v := by unfold gainBound; positivity
        rw [hg]
        exact hB
  · by_cases huy : u = y
    · subst u
      by_cases hvx : v = x
      · subst v
        have hg : g x y y x ≤ 3/8 := by
          rw [g_comm]
          exact g_added_le hxy hadd
        have hB : gainBound x y y x = 3/8 := by
          unfold gainBound
          simp [hxy, hxy.symm, not_mem_leftNbrs_self]
        rw [hB]
        exact hg
      · have hvy : v ≠ y := by intro h; exact huv (by rw [h])
        have hg_eq : g x y y v = g y x y v := by
          unfold g
          rw [Aug_comm x y]
        have hle := edist_le_three_all hn y v
        have hg_at := g_at_x (x := y) (y := x) (z := v) hxy.symm hvy hvx hle
        by_cases hcond : (GG n).edist y v = 3 ∧ (GG n).Adj x v
        · have hg : g x y y v = 1/8 := by
            rw [hg_eq, hg_at, if_pos hcond]
          have hmem : v ∈ leftNbrs x := by
            obtain ⟨i, j, hyi, hvj⟩ := edist_eq_three_left hn hcond.1
            rw [hvj] at hcond ⊢
            exact (mem_leftNbrs_inl_iff x j).mpr hcond.2.symm
          have hB : gainBound x y y v = 1/8 := by
            unfold gainBound
            simp [hvy, hvx, hmem, hxy, hxy.symm]
          rw [hB, hg]
        · have hg : g x y y v = 0 := by
            rw [hg_eq, hg_at, if_neg hcond]
          have hB : 0 ≤ gainBound x y y v := by unfold gainBound; positivity
          rw [hg]
          exact hB
    · by_cases hvx : v = x
      · subst v
        have hg_eq : g x y u x = g x y x u := g_comm x y u x
        have hle := edist_le_three_all hn x u
        have hg_at := g_at_x (x := x) (y := y) (z := u) hxy hux huy hle
        by_cases hcond : (GG n).edist x u = 3 ∧ (GG n).Adj y u
        · have hg : g x y u x = 1/8 := by
            rw [hg_eq, hg_at, if_pos hcond]
          have hmem : u ∈ leftNbrs y := by
            obtain ⟨i, j, hxi, huj⟩ := edist_eq_three_left hn hcond.1
            rw [huj] at hcond ⊢
            exact (mem_leftNbrs_inl_iff y j).mpr hcond.2.symm
          have hB : gainBound x y u x = 1/8 := by
            unfold gainBound
            simp [hux, huy, hmem, hxy, hxy.symm]
          rw [hB, hg]
        · have hg : g x y u x = 0 := by
            rw [hg_eq, hg_at, if_neg hcond]
          have hB : 0 ≤ gainBound x y u x := by unfold gainBound; positivity
          rw [hg]
          exact hB
      · by_cases hvy : v = y
        · subst v
          have hg_eq1 : g x y u y = g x y y u := g_comm x y u y
          have hg_eq2 : g x y y u = g y x y u := by
            unfold g
            rw [Aug_comm x y]
          have hle := edist_le_three_all hn y u
          have hg_at := g_at_x (x := y) (y := x) (z := u) hxy.symm huy hux hle
          by_cases hcond : (GG n).edist y u = 3 ∧ (GG n).Adj x u
          · have hg : g x y u y = 1/8 := by
              rw [hg_eq1, hg_eq2, hg_at, if_pos hcond]
            have hmem : u ∈ leftNbrs x := by
              obtain ⟨i, j, hyi, huj⟩ := edist_eq_three_left hn hcond.1
              rw [huj] at hcond ⊢
              exact (mem_leftNbrs_inl_iff x j).mpr hcond.2.symm
            have hB : gainBound x y u y = 1/8 := by
              unfold gainBound
              simp [hux, huy, hmem, hxy, hxy.symm]
            rw [hB, hg]
          · have hg : g x y u y = 0 := by
              rw [hg_eq1, hg_eq2, hg_at, if_neg hcond]
            have hB : 0 ≤ gainBound x y u y := by unfold gainBound; positivity
            rw [hg]
            exact hB
        · have hle := edist_le_three_all hn u v
          have hne0 : (GG n).edist u v ≠ 0 := by
            intro h0
            exact huv (edist_eq_zero_iff.mp h0)
          rcases edist_eq_one_or_two_or_three hle hne0 with h1 | h2 | h3
          · have hg : g x y u v = 0 := g_eq_zero_of_old_one hxy h1
            have hB : 0 ≤ gainBound x y u v := by unfold gainBound; positivity
            rw [hg]; exact hB
          · have hnot : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
              rintro (⟨hux', hvy'⟩ | ⟨huy', hvx'⟩)
              · exact hux hux'
              · exact huy huy'
            have hg : g x y u v = 0 := g_eq_zero_of_old_two hxy h2 hnot
            have hB : 0 ≤ gainBound x y u v := by unfold gainBound; positivity
            rw [hg]; exact hB
          · have hg : g x y u v = 0 :=
              g_eq_zero_of_old_three_away hxy h3 hux huy hvx hvy
            have hB : gainBound x y u v = 0 := by
              unfold gainBound
              simp [hux, huy, hvx, hvy]
            rw [hg, hB]

lemma sum_indicator {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℚ) :
    ∑ x, (if p x then c else 0) = ((Finset.univ.filter p).card : ℚ) * c := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

lemma sum_sum_delta_pair {α : Type*} [Fintype α] [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (c : ℚ) :
    ∑ u, ∑ v ∈ (Finset.univ : Finset α).erase u, (if u = x ∧ v = y then c else 0) = c := by
  have hrow : ∀ u : α, ∑ v ∈ (Finset.univ : Finset α).erase u,
      (if u = x ∧ v = y then c else 0) = if u = x then c else 0 := by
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
  calc ∑ u, ∑ v ∈ (Finset.univ : Finset α).erase u, (if u = x ∧ v = y then c else 0)
      = ∑ u, (if u = x then c else 0) := Finset.sum_congr rfl fun u _ => hrow u
    _ = c := by rw [Finset.sum_ite_eq']; simp

lemma sum_sum_row_mem {α : Type*} [Fintype α] [DecidableEq α] (x : α) (S : Finset α)
    (hxS : x ∉ S) (c : ℚ) :
    ∑ u, ∑ v ∈ (Finset.univ : Finset α).erase u,
      (if u = x ∧ v ∈ S then c else 0) = (S.card : ℚ) * c := by
  rw [Finset.sum_eq_single x]
  · simp only [true_and]
    have h := Finset.sum_erase_add (Finset.univ : Finset α)
      (fun v => (if v ∈ S then c else 0)) (Finset.mem_univ x)
    rw [if_neg hxS, add_zero] at h
    rw [h, sum_indicator]
    have hfilter : (Finset.univ.filter (fun v => v ∈ S)) = S := by
      ext v; simp
    rw [hfilter]
  · intro u _ hux
    simp [hux]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma sum_sum_col_mem {α : Type*} [Fintype α] [DecidableEq α] (x : α) (S : Finset α)
    (hxS : x ∉ S) (c : ℚ) :
    ∑ u, ∑ v ∈ (Finset.univ : Finset α).erase u,
      (if v = x ∧ u ∈ S then c else 0) = (S.card : ℚ) * c := by
  trans ∑ u, (if u ∈ S then c else 0)
  · apply Finset.sum_congr rfl
    intro u _
    by_cases hux : u = x
    · subst hux
      rw [Finset.sum_eq_zero]
      · simp [hxS]
      · intro v hv
        rw [Finset.mem_erase] at hv
        simp [hv.1]
    · have hmem : x ∈ (Finset.univ : Finset α).erase u :=
        Finset.mem_erase.2 ⟨Ne.symm hux, Finset.mem_univ x⟩
      rw [Finset.sum_eq_single x]
      · simp [hux]
      · intro v _ hvx
        simp [hvx]
      · intro h
        exact absurd hmem h
  · rw [sum_indicator]
    have hfilter : (Finset.univ.filter (fun u => u ∈ S)) = S := by
      ext u; simp
    rw [hfilter]

lemma sum_gainBound_le {x y : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (hxB : x ∉ leftNbrs y) (hyA : y ∉ leftNbrs x) :
    ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u, gainBound x y u v ≤
      3/4 + (((leftNbrs x).card : ℚ) + (leftNbrs y).card) / 4 := by
  have h1 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if u = x ∧ v = y then (3/8 : ℚ) else 0) = 3/8 :=
    sum_sum_delta_pair x y hxy (3/8)
  have h2 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if u = y ∧ v = x then (3/8 : ℚ) else 0) = 3/8 :=
    sum_sum_delta_pair y x hxy.symm (3/8)
  have h3 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if u = x ∧ v ∈ leftNbrs y then (1/8 : ℚ) else 0) =
      ((leftNbrs y).card : ℚ) * (1/8) :=
    sum_sum_row_mem x (leftNbrs y) hxB (1/8)
  have h4 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if v = x ∧ u ∈ leftNbrs y then (1/8 : ℚ) else 0) =
      ((leftNbrs y).card : ℚ) * (1/8) :=
    sum_sum_col_mem x (leftNbrs y) hxB (1/8)
  have h5 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if u = y ∧ v ∈ leftNbrs x then (1/8 : ℚ) else 0) =
      ((leftNbrs x).card : ℚ) * (1/8) :=
    sum_sum_row_mem y (leftNbrs x) hyA (1/8)
  have h6 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if v = y ∧ u ∈ leftNbrs x then (1/8 : ℚ) else 0) =
      ((leftNbrs x).card : ℚ) * (1/8) :=
    sum_sum_col_mem y (leftNbrs x) hyA (1/8)
  simp only [gainBound, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, h5, h6]
  exact le_of_eq (by ring)

lemma closeness_aug_eq {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (x y : V) :
    closeness (Aug H x y) = closeness H +
      ∑ u, ∑ v ∈ (Finset.univ : Finset V).erase u,
        (weight ((Aug H x y).edist u v) - weight (H.edist u v)) := by
  simp only [closeness]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  ring

lemma sum_gainBound_le_seven {x y : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (hxB : x ∉ leftNbrs y) (hyA : y ∉ leftNbrs x) :
    ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u, gainBound x y u v ≤ 7/4 := by
  have h := sum_gainBound_le hxy hxB hyA
  have hx := card_leftNbrs_le_two x
  have hy := card_leftNbrs_le_two y
  have hxq : ((leftNbrs x).card : ℚ) ≤ 2 := by exact_mod_cast hx
  have hyq : ((leftNbrs y).card : ℚ) ≤ 2 := by exact_mod_cast hy
  nlinarith

lemma closeness_aug_le (hn : 5 ≤ n) {x y : Fin n ⊕ Fin n}
    (hxy : x ≠ y) (hnon : ¬ (GG n).Adj x y)
    (hadd : (GG n).edist x y = 2 ∨ (GG n).edist x y = 3) :
    closeness (Aug (GG n) x y) ≤ closeness (GG n) + 7/4 := by
  rw [closeness_aug_eq]
  have hsum_eq : (∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
        (weight ((Aug (GG n) x y).edist u v) - weight ((GG n).edist u v))) =
      ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u, g x y u v := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    rfl
  rw [hsum_eq]
  have hxB : x ∉ leftNbrs y := by
    intro h
    rw [mem_leftNbrs] at h
    obtain ⟨i, hx, hadj⟩ := h
    exact hnon hadj
  have hyA : y ∉ leftNbrs x := by
    intro h
    rw [mem_leftNbrs] at h
    obtain ⟨i, hy, hadj⟩ := h
    exact hnon hadj.symm
  have hsumle : (∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u, g x y u v) ≤
      ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u, gainBound x y u v := by
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v hv
    exact g_pointwise_le hn hxy hnon hadd (Ne.symm (Finset.mem_erase.mp hv).1)
  have hB := sum_gainBound_le_seven hxy hxB hyA
  linarith


lemma leftNbrs_inl_five (hn : 7 ≤ n) :
    leftNbrs (Sum.inl (⟨5, by omega⟩ : Fin n)) =
      ({Sum.inl (⟨4, by omega⟩ : Fin n), Sum.inl (⟨6, by omega⟩ : Fin n)} :
        Finset (Fin n ⊕ Fin n)) := by
  ext z
  rcases z with k | k
  · have h5v : ((⟨5, by omega⟩ : Fin n)).val = 5 := rfl
    simp only [leftNbrs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
    constructor
    · rintro ⟨j, hj, hjk⟩
      rw [hjk] at hj
      rw [pathGraph_adj] at hj
      rw [h5v] at hj
      have hk : k.val = 4 ∨ k.val = 6 := by omega
      rcases hk with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    · rintro (h | h)
      · refine ⟨k, ?_, rfl⟩
        rw [h, pathGraph_adj]; norm_num
      · refine ⟨k, ?_, rfl⟩
        rw [h, pathGraph_adj]; norm_num
  · simp [leftNbrs]

lemma leftNbrs_inl_one (hn : 7 ≤ n) :
    leftNbrs (Sum.inl (⟨1, by omega⟩ : Fin n)) =
      ({Sum.inl (⟨0, by omega⟩ : Fin n), Sum.inl (⟨2, by omega⟩ : Fin n)} :
        Finset (Fin n ⊕ Fin n)) := by
  ext z
  rcases z with k | k
  · have h1v : ((⟨1, by omega⟩ : Fin n)).val = 1 := rfl
    simp only [leftNbrs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq]
    constructor
    · rintro ⟨j, hj, hjk⟩
      rw [hjk] at hj
      rw [pathGraph_adj] at hj
      rw [h1v] at hj
      have hk : k.val = 0 ∨ k.val = 2 := by omega
      rcases hk with h | h
      · left; exact Fin.ext h
      · right; exact Fin.ext h
    · rintro (h | h)
      · refine ⟨k, ?_, rfl⟩
        rw [h, pathGraph_adj]; norm_num
      · refine ⟨k, ?_, rfl⟩
        rw [h, pathGraph_adj]; norm_num
  · simp [leftNbrs]

section Exact

def L0 (hn : 7 ≤ n) : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
def L1 (hn : 7 ≤ n) : Fin n ⊕ Fin n := Sum.inl ⟨1, by omega⟩
def L2 (hn : 7 ≤ n) : Fin n ⊕ Fin n := Sum.inl ⟨2, by omega⟩
def L4 (hn : 7 ≤ n) : Fin n ⊕ Fin n := Sum.inl ⟨4, by omega⟩
def L5 (hn : 7 ≤ n) : Fin n ⊕ Fin n := Sum.inl ⟨5, by omega⟩
def L6 (hn : 7 ≤ n) : Fin n ⊕ Fin n := Sum.inl ⟨6, by omega⟩

lemma leftNbrs_L5 (hn : 7 ≤ n) : leftNbrs (L5 hn) = {L4 hn, L6 hn} := by
  simpa [L4, L5, L6] using leftNbrs_inl_five hn

lemma leftNbrs_L1 (hn : 7 ≤ n) : leftNbrs (L1 hn) = {L0 hn, L2 hn} := by
  simpa [L0, L1, L2] using leftNbrs_inl_one hn

lemma card_leftNbrs_L1 (hn : 7 ≤ n) : (leftNbrs (L1 hn)).card = 2 := by
  rw [leftNbrs_L1 hn]
  rw [Finset.card_pair]
  intro h
  have hv := congrArg Fin.val (Sum.inl.inj h)
  simp [L0, L2] at hv

lemma card_leftNbrs_L5 (hn : 7 ≤ n) : (leftNbrs (L5 hn)).card = 2 := by
  rw [leftNbrs_L5 hn]
  rw [Finset.card_pair]
  intro h
  have hv := congrArg Fin.val (Sum.inl.inj h)
  simp [L4, L6] at hv

lemma edist_L1_L4 (hn : 7 ≤ n) : (GG n).edist (L1 hn) (L4 hn) = 3 := by
  simp only [L1, L4]
  rw [edist_inl_inl]
  simp [ldist, Nat.dist]

lemma adj_L5_L4 (hn : 7 ≤ n) : (GG n).Adj (L5 hn) (L4 hn) := by
  rw [L5, L4, GG_adj_inl_inl, pathGraph_adj]
  simp

lemma edist_L1_L6 (hn : 7 ≤ n) : (GG n).edist (L1 hn) (L6 hn) = 3 := by
  simp only [L1, L6]
  rw [edist_inl_inl]
  simp [ldist, Nat.dist]

lemma adj_L5_L6 (hn : 7 ≤ n) : (GG n).Adj (L5 hn) (L6 hn) := by
  rw [L5, L6, GG_adj_inl_inl, pathGraph_adj]
  simp

lemma edist_L5_L0 (hn : 7 ≤ n) : (GG n).edist (L5 hn) (L0 hn) = 3 := by
  simp only [L5, L0]
  rw [edist_inl_inl]
  simp [ldist, Nat.dist]

lemma adj_L1_L0 (hn : 7 ≤ n) : (GG n).Adj (L1 hn) (L0 hn) := by
  rw [L1, L0, GG_adj_inl_inl, pathGraph_adj]
  simp

lemma edist_L5_L2 (hn : 7 ≤ n) : (GG n).edist (L5 hn) (L2 hn) = 3 := by
  simp only [L5, L2]
  rw [edist_inl_inl]
  simp [ldist, Nat.dist]

lemma adj_L1_L2 (hn : 7 ≤ n) : (GG n).Adj (L1 hn) (L2 hn) := by
  rw [L1, L2, GG_adj_inl_inl, pathGraph_adj]
  simp

lemma edist_L1_L5 (hn : 7 ≤ n) : (GG n).edist (L1 hn) (L5 hn) = 3 := by
  simp only [L1, L5]
  rw [edist_inl_inl]
  simp [ldist, Nat.dist]

end Exact

lemma cond15 (hn : 7 ≤ n) (v : Fin n ⊕ Fin n) :
    ((GG n).edist (L1 hn) v = 3 ∧ (GG n).Adj (L5 hn) v) ↔ v ∈ leftNbrs (L5 hn) := by
  constructor
  · rintro ⟨h3, hadj⟩
    obtain ⟨i, j, h1i, hvj⟩ := edist_eq_three_left (by omega) h3
    rw [hvj] at hadj ⊢
    exact (mem_leftNbrs_inl_iff (L5 hn) j).mpr hadj.symm
  · intro hmem
    rw [leftNbrs_L5 hn] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨edist_L1_L4 hn, adj_L5_L4 hn⟩
    · exact ⟨edist_L1_L6 hn, adj_L5_L6 hn⟩

lemma cond51 (hn : 7 ≤ n) (v : Fin n ⊕ Fin n) :
    ((GG n).edist (L5 hn) v = 3 ∧ (GG n).Adj (L1 hn) v) ↔ v ∈ leftNbrs (L1 hn) := by
  constructor
  · rintro ⟨h3, hadj⟩
    obtain ⟨i, j, h1i, hvj⟩ := edist_eq_three_left (by omega) h3
    rw [hvj] at hadj ⊢
    exact (mem_leftNbrs_inl_iff (L1 hn) j).mpr hadj.symm
  · intro hmem
    rw [leftNbrs_L1 hn] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨edist_L5_L0 hn, adj_L1_L0 hn⟩
    · exact ⟨edist_L5_L2 hn, adj_L1_L2 hn⟩

lemma sum_gainBound_eq {x y : Fin n ⊕ Fin n} (hxy : x ≠ y)
    (hxB : x ∉ leftNbrs y) (hyA : y ∉ leftNbrs x) :
    ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u, gainBound x y u v =
      3/4 + (((leftNbrs x).card : ℚ) + (leftNbrs y).card) / 4 := by
  have h1 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if u = x ∧ v = y then (3/8 : ℚ) else 0) = 3/8 :=
    sum_sum_delta_pair x y hxy (3/8)
  have h2 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if u = y ∧ v = x then (3/8 : ℚ) else 0) = 3/8 :=
    sum_sum_delta_pair y x hxy.symm (3/8)
  have h3 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if u = x ∧ v ∈ leftNbrs y then (1/8 : ℚ) else 0) =
      ((leftNbrs y).card : ℚ) * (1/8) :=
    sum_sum_row_mem x (leftNbrs y) hxB (1/8)
  have h4 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if v = x ∧ u ∈ leftNbrs y then (1/8 : ℚ) else 0) =
      ((leftNbrs y).card : ℚ) * (1/8) :=
    sum_sum_col_mem x (leftNbrs y) hxB (1/8)
  have h5 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if u = y ∧ v ∈ leftNbrs x then (1/8 : ℚ) else 0) =
      ((leftNbrs x).card : ℚ) * (1/8) :=
    sum_sum_row_mem y (leftNbrs x) hyA (1/8)
  have h6 : ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
      (if v = y ∧ u ∈ leftNbrs x then (1/8 : ℚ) else 0) =
      ((leftNbrs x).card : ℚ) * (1/8) :=
    sum_sum_col_mem y (leftNbrs x) hyA (1/8)
  simp only [gainBound, Finset.sum_add_distrib]
  rw [h1, h2, h3, h4, h5, h6]
  ring

lemma g_L1L5_eq (hn : 7 ≤ n) {u v : Fin n ⊕ Fin n} (huv : u ≠ v) :
    g (L1 hn) (L5 hn) u v = gainBound (L1 hn) (L5 hn) u v := by
  have hxy : L1 hn ≠ L5 hn := by
    intro h
    have hv := congrArg Fin.val (Sum.inl.inj h)
    simp [L1, L5] at hv
  have hnon : ¬ (GG n).Adj (L1 hn) (L5 hn) := by
    rw [L1, L5, GG_adj_inl_inl, pathGraph_adj]
    simp
  by_cases hux : u = L1 hn
  · subst u
    by_cases hvy : v = L5 hn
    · subst v
      have hnew : (Aug (GG n) (L1 hn) (L5 hn)).edist (L1 hn) (L5 hn) = 1 :=
        edist_eq_one_iff_adj.mpr
          ((aug_adj hxy (L1 hn) (L5 hn)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
      have hg : g (L1 hn) (L5 hn) (L1 hn) (L5 hn) = 3/8 := by
        rw [g, hnew, edist_L1_L5 hn, weight_one, weight_three]
        norm_num
      have hB : gainBound (L1 hn) (L5 hn) (L1 hn) (L5 hn) = 3/8 := by
        unfold gainBound
        simp [hxy, hxy.symm, not_mem_leftNbrs_self,
          not_mem_leftNbrs_of_not_adj hnon,
          not_mem_leftNbrs_of_not_adj (fun h => hnon h.symm)]
      rw [hg, hB]
    · have hvx : v ≠ L1 hn := by intro h; exact huv (by rw [h])
      have hg_at := g_at_x (x := L1 hn) (y := L5 hn) (z := v) hxy hvx hvy
        (edist_le_three_all (by omega) (L1 hn) v)
      have hB : gainBound (L1 hn) (L5 hn) (L1 hn) v =
          (if v ∈ leftNbrs (L5 hn) then (1/8 : ℚ) else 0) := by
        unfold gainBound
        simp [hxy, hvy, hvx]
      calc g (L1 hn) (L5 hn) (L1 hn) v
          = (if (GG n).edist (L1 hn) v = 3 ∧ (GG n).Adj (L5 hn) v then (1/8 : ℚ) else 0) :=
            hg_at
        _ = (if v ∈ leftNbrs (L5 hn) then (1/8 : ℚ) else 0) := by simp only [cond15 hn v]
        _ = gainBound (L1 hn) (L5 hn) (L1 hn) v := hB.symm
  · by_cases huy : u = L5 hn
    · subst u
      by_cases hvx : v = L1 hn
      · subst v
        have hg_eq : g (L1 hn) (L5 hn) (L5 hn) (L1 hn) =
            g (L1 hn) (L5 hn) (L1 hn) (L5 hn) := g_comm _ _ _ _
        have hg : g (L1 hn) (L5 hn) (L5 hn) (L1 hn) = 3/8 := by
          rw [hg_eq]
          have hnew : (Aug (GG n) (L1 hn) (L5 hn)).edist (L1 hn) (L5 hn) = 1 :=
            edist_eq_one_iff_adj.mpr
              ((aug_adj hxy (L1 hn) (L5 hn)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          rw [g, hnew, edist_L1_L5 hn, weight_one, weight_three]
          norm_num
        have hB : gainBound (L1 hn) (L5 hn) (L5 hn) (L1 hn) = 3/8 := by
          unfold gainBound
          simp [hxy, hxy.symm, not_mem_leftNbrs_self,
            not_mem_leftNbrs_of_not_adj hnon,
            not_mem_leftNbrs_of_not_adj (fun h => hnon h.symm)]
        rw [hg, hB]
      · have hvy : v ≠ L5 hn := by intro h; exact huv (by rw [h])
        have hg_eq : g (L1 hn) (L5 hn) (L5 hn) v = g (L5 hn) (L1 hn) (L5 hn) v := by
          unfold g
          rw [Aug_comm]
        have hg_at := g_at_x (x := L5 hn) (y := L1 hn) (z := v) hxy.symm hvy hvx
          (edist_le_three_all (by omega) (L5 hn) v)
        have hB : gainBound (L1 hn) (L5 hn) (L5 hn) v =
            (if v ∈ leftNbrs (L1 hn) then (1/8 : ℚ) else 0) := by
          unfold gainBound
          simp [hxy, hxy.symm, hvy, hvx]
        calc g (L1 hn) (L5 hn) (L5 hn) v
            = (if (GG n).edist (L5 hn) v = 3 ∧ (GG n).Adj (L1 hn) v then (1/8 : ℚ) else 0) := by
              rw [hg_eq, hg_at]
          _ = (if v ∈ leftNbrs (L1 hn) then (1/8 : ℚ) else 0) := by simp only [cond51 hn v]
          _ = gainBound (L1 hn) (L5 hn) (L5 hn) v := hB.symm
    · by_cases hvx : v = L1 hn
      · subst v
        have hg_eq : g (L1 hn) (L5 hn) u (L1 hn) = g (L1 hn) (L5 hn) (L1 hn) u :=
          g_comm _ _ _ _
        have hg_at := g_at_x (x := L1 hn) (y := L5 hn) (z := u) hxy hux huy
          (edist_le_three_all (by omega) (L1 hn) u)
        have hB : gainBound (L1 hn) (L5 hn) u (L1 hn) =
            (if u ∈ leftNbrs (L5 hn) then (1/8 : ℚ) else 0) := by
          unfold gainBound
          simp [hux, huy, hxy, hxy.symm]
        calc g (L1 hn) (L5 hn) u (L1 hn)
            = (if (GG n).edist (L1 hn) u = 3 ∧ (GG n).Adj (L5 hn) u then (1/8 : ℚ) else 0) := by
              rw [hg_eq, hg_at]
          _ = (if u ∈ leftNbrs (L5 hn) then (1/8 : ℚ) else 0) := by simp only [cond15 hn u]
          _ = gainBound (L1 hn) (L5 hn) u (L1 hn) := hB.symm
      · by_cases hvy : v = L5 hn
        · subst v
          have hg_eq1 : g (L1 hn) (L5 hn) u (L5 hn) =
              g (L1 hn) (L5 hn) (L5 hn) u := g_comm _ _ _ _
          have hg_eq2 : g (L1 hn) (L5 hn) (L5 hn) u =
              g (L5 hn) (L1 hn) (L5 hn) u := by
            unfold g
            rw [Aug_comm]
          have hg_at := g_at_x (x := L5 hn) (y := L1 hn) (z := u) hxy.symm huy hux
            (edist_le_three_all (by omega) (L5 hn) u)
          have hB : gainBound (L1 hn) (L5 hn) u (L5 hn) =
              (if u ∈ leftNbrs (L1 hn) then (1/8 : ℚ) else 0) := by
            unfold gainBound
            simp [hux, huy, hxy, hxy.symm]
          calc g (L1 hn) (L5 hn) u (L5 hn)
              = (if (GG n).edist (L5 hn) u = 3 ∧ (GG n).Adj (L1 hn) u then (1/8 : ℚ) else 0) := by
                rw [hg_eq1, hg_eq2, hg_at]
            _ = (if u ∈ leftNbrs (L1 hn) then (1/8 : ℚ) else 0) := by simp only [cond51 hn u]
            _ = gainBound (L1 hn) (L5 hn) u (L5 hn) := hB.symm
        · have hle := edist_le_three_all (by omega) u v
          have hne0 : (GG n).edist u v ≠ 0 := by
            intro h0; exact huv (edist_eq_zero_iff.mp h0)
          have hg : g (L1 hn) (L5 hn) u v = 0 := by
            rcases edist_eq_one_or_two_or_three hle hne0 with h1 | h2 | h3
            · exact g_eq_zero_of_old_one hxy h1
            · exact g_eq_zero_of_old_two hxy h2 (by
                rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
                · exact hux hu
                · exact huy hu)
            · exact g_eq_zero_of_old_three_away hxy h3 hux huy hvx hvy
          have hB : gainBound (L1 hn) (L5 hn) u v = 0 := by
            unfold gainBound
            simp [hux, huy, hvx, hvy]
          rw [hg, hB]

lemma closeness_aug_L1L5 (hn : 7 ≤ n) :
    closeness (Aug (GG n) (Sum.inl (⟨1, by omega⟩ : Fin n))
      (Sum.inl (⟨5, by omega⟩ : Fin n))) = closeness (GG n) + 7/4 := by
  change closeness (Aug (GG n) (L1 hn) (L5 hn)) = closeness (GG n) + 7/4
  have hxy : L1 hn ≠ L5 hn := by
    intro h
    have hv := congrArg Fin.val (Sum.inl.inj h)
    simp [L1, L5] at hv
  have hnon : ¬ (GG n).Adj (L1 hn) (L5 hn) := by
    rw [L1, L5, GG_adj_inl_inl, pathGraph_adj]
    simp
  rw [closeness_aug_eq]
  have hsum : (∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
        (weight ((Aug (GG n) (L1 hn) (L5 hn)).edist u v) - weight ((GG n).edist u v))) =
      ∑ u, ∑ v ∈ (Finset.univ : Finset (Fin n ⊕ Fin n)).erase u,
        gainBound (L1 hn) (L5 hn) u v := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v hv
    exact g_L1L5_eq hn (Ne.symm (Finset.mem_erase.mp hv).1)
  rw [hsum]
  have hxB : L1 hn ∉ leftNbrs (L5 hn) := not_mem_leftNbrs_of_not_adj hnon
  have hyA : L5 hn ∉ leftNbrs (L1 hn) :=
    not_mem_leftNbrs_of_not_adj (fun h => hnon h.symm)
  rw [sum_gainBound_eq (x := L1 hn) (y := L5 hn) hxy hxB hyA,
    card_leftNbrs_L1 hn, card_leftNbrs_L5 hn]
  norm_num

open SimpleGraph in
theorem solution (n : ℕ) (hn : 7 ≤ n) :
    additional (compPrism (pathGraph n)) = (((9 * (n : ℚ) ^ 2 + 3 * n + 8) / 8 : ℚ) : WithBot ℚ) := by
  have hn5 : 5 ≤ n := by omega
  have hC : closeness (GG n) = (9 * (n : ℚ) ^ 2 + 3 * n - 6) / 8 := by
    simpa [GG, PG] using thm9 n hn5
  rw [additional]
  let F : Sym2 (Fin n ⊕ Fin n) → WithBot ℚ := fun e =>
    ((closeness (GG n ⊔ fromEdgeSet {e}) : ℚ) : WithBot ℚ)
  change (GG n)ᶜ.edgeFinset.sup F = _
  have hbound : ∀ e ∈ (GG n)ᶜ.edgeFinset,
      F e ≤ (((9 * (n : ℚ) ^ 2 + 3 * n - 6) / 8 + 7/4 : ℚ) : WithBot ℚ) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeFinset, mem_edgeSet, compl_adj] at he
      obtain ⟨hxy, hnon⟩ := he
      rcases x with i | i <;> rcases y with j | j
      · have hij : i ≠ j := by intro h; exact hxy (by simp [h])
        have hp : ¬ (PG n).Adj i j := by
          intro h; exact hnon ((GG_adj_inl_inl).mpr h)
        have h1 : ¬ ldist i j = 1 := fun h => hp (ldist_eq_one_iff_adj.mp h)
        have hd := edist_inl_inl (n := n) i j
        rw [if_neg hij, if_neg h1] at hd
        have hadd : (GG n).edist (Sum.inl i) (Sum.inl j) = 2 ∨
            (GG n).edist (Sum.inl i) (Sum.inl j) = 3 := by
          by_cases h2 : ldist i j = 2
          · left; rw [hd, if_pos h2]
          · right; rw [hd, if_neg h2]
        have hle := closeness_aug_le hn5 hxy hnon hadd
        rw [hC] at hle
        change ((closeness (Aug (GG n) (Sum.inl i) (Sum.inl j)) : ℚ) : WithBot ℚ) ≤ _
        exact_mod_cast hle
      · have hij : i ≠ j := by
          intro h; exact hnon ((GG_adj_inl_inr).mpr h)
        have hxy' : (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j := by simp
        have hadd : (GG n).edist (Sum.inl i) (Sum.inr j) = 2 ∨
            (GG n).edist (Sum.inl i) (Sum.inr j) = 3 := by
          left
          rw [edist_inl_inr, if_neg hij]
        have hle := closeness_aug_le hn5 hxy' hnon hadd
        rw [hC] at hle
        change ((closeness (Aug (GG n) (Sum.inl i) (Sum.inr j)) : ℚ) : WithBot ℚ) ≤ _
        exact_mod_cast hle
      · have hij : i ≠ j := by
          intro h; exact hnon ((GG_adj_inr_inl).mpr h)
        have hxy' : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inl j := by simp
        have hadd : (GG n).edist (Sum.inr i) (Sum.inl j) = 2 ∨
            (GG n).edist (Sum.inr i) (Sum.inl j) = 3 := by
          left
          rw [edist_inr_inl, if_neg hij]
        have hle := closeness_aug_le hn5 hxy' hnon hadd
        rw [hC] at hle
        change ((closeness (Aug (GG n) (Sum.inr i) (Sum.inl j)) : ℚ) : WithBot ℚ) ≤ _
        exact_mod_cast hle
      · have hij : i ≠ j := by intro h; exact hxy (by simp [h])
        have hxy' : (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr j := by simp [hij]
        have hadd : (GG n).edist (Sum.inr i) (Sum.inr j) = 2 ∨
            (GG n).edist (Sum.inr i) (Sum.inr j) = 3 := by
          left
          exact le_antisymm (edist_inr_inr_le_two hn5 i j)
            (two_le_edist hxy' hnon)
        have hle := closeness_aug_le hn5 hxy' hnon hadd
        rw [hC] at hle
        change ((closeness (Aug (GG n) (Sum.inr i) (Sum.inr j)) : ℚ) : WithBot ℚ) ≤ _
        exact_mod_cast hle
  have hsup_le : (GG n)ᶜ.edgeFinset.sup F ≤
      (((9 * (n : ℚ) ^ 2 + 3 * n - 6) / 8 + 7/4 : ℚ) : WithBot ℚ) :=
    Finset.sup_le hbound
  let l1 : Fin n := ⟨1, by omega⟩
  let l5 : Fin n := ⟨5, by omega⟩
  let e0 : Sym2 (Fin n ⊕ Fin n) := s(Sum.inl l1, Sum.inl l5)
  have h15 : l1 ≠ l5 := by
    intro h
    have hv := congrArg Fin.val h
    simp [l1, l5] at hv
  have he0 : e0 ∈ (GG n)ᶜ.edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet, compl_adj]
    constructor
    · intro h
      exact h15 (Sum.inl.inj h)
    · rw [GG_adj_inl_inl, pathGraph_adj]
      simp only [l1, l5]
      omega
  have hL : closeness (Aug (GG n) (Sum.inl l1) (Sum.inl l5)) = closeness (GG n) + 7/4 := by
    simpa [l1, l5] using closeness_aug_L1L5 hn
  have he0val : F e0 = (((9 * (n : ℚ) ^ 2 + 3 * n - 6) / 8 + 7/4 : ℚ) : WithBot ℚ) := by
    simp only [F, e0]
    change ((closeness (Aug (GG n) (Sum.inl l1) (Sum.inl l5)) : ℚ) : WithBot ℚ) = _
    rw [hL, hC]
  have hlow : (((9 * (n : ℚ) ^ 2 + 3 * n - 6) / 8 + 7/4 : ℚ) : WithBot ℚ) ≤
      (GG n)ᶜ.edgeFinset.sup F := by
    rw [← he0val]
    exact Finset.le_sup (f := F) he0
  have heq : (GG n)ᶜ.edgeFinset.sup F = ((closeness (GG n) + 7/4 : ℚ) : WithBot ℚ) := by
    apply le_antisymm
    · simpa [hC] using hsup_le
    · simpa [hC] using hlow
  rw [heq, hC]
  congr 1
  push_cast
  ring

end Dangalchev2026

open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) (hn : 7 ≤ n) :
    additional (compPrism (pathGraph n)) =
      (((9 * (n : ℚ) ^ 2 + 3 * n + 8) / 8 : ℚ) : WithBot ℚ) :=
  Dangalchev2026.solution n hn
