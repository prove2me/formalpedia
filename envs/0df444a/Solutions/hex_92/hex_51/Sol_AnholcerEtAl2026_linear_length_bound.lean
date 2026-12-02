-- Prove2me | solution 1 for AnholcerEtAl2026.linear_length_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T18:01:14.697254+00:00
-- url     : https://prove2.me/submissions/9d1cac49-2c5b-4e57-84c2-7e490433d36b

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Theorems.hex_d3.hex_35.Thm_AnholcerEtAl2026_pair_budget
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Finset.Fin

namespace AnholcerEtAl2026
open Finset

theorem linear_three_le_vertices {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hG : ∀ v, 3 ≤ (G.connectedComponentMk v).supp.ncard) : 3 ≤ n := by
  have h := Set.ncard_le_ncard (Set.subset_univ (G.connectedComponentMk ⟨0, hn⟩).supp)
  simpa using (hG ⟨0, hn⟩).trans h

theorem linear_exists_neighbor {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ v, 3 ≤ (G.connectedComponentMk v).supp.ncard) (i : Fin n) :
    ∃ j, G.Adj i j := by
  by_contra! h
  have hsub : (G.connectedComponentMk i).supp ⊆ {i} := by
    intro j hj
    have hr : G.Reachable i j :=
      (SimpleGraph.ConnectedComponent.eq.mp hj).symm
    obtain ⟨p⟩ := hr
    cases p with
    | nil => exact Set.mem_singleton _
    | cons hadj _ => exact (h _ hadj).elim
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_singleton] at hcard
  exact (by decide : ¬ 3 ≤ 1) ((hG i).trans hcard)

theorem linear_exists_third_neighbor {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ v, 3 ≤ (G.connectedComponentMk v).supp.ncard) {i j : Fin n} (hij : G.Adj i j) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ (G.Adj i k ∨ G.Adj j k) := by
  by_contra! h
  have hwalk {a b : Fin n} (p : G.Walk a b) : a = i ∨ a = j → b = i ∨ b = j := by
    induction p with
    | nil => exact id
    | cons hadj _ ih =>
      rintro (rfl | rfl)
      · apply ih
        by_contra! hk
        exact (h _ hk.1 hk.2).1 hadj
      · apply ih
        by_contra! hk
        exact (h _ hk.1 hk.2).2 hadj
  have hsub : (G.connectedComponentMk i).supp ⊆ {i, j} := by
    intro k hk
    have hr : G.Reachable i k :=
      (SimpleGraph.ConnectedComponent.eq.mp hk).symm
    obtain ⟨p⟩ := hr
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hwalk p (.inl rfl)
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_pair hij.ne] at hcard
  exact (by decide : ¬ 3 ≤ 2) ((hG i).trans hcard)

theorem linear_indepNum_range {n : ℕ} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    (hG : ∀ v, 3 ≤ (G.connectedComponentMk v).supp.ncard) :
    1 ≤ G.indepNum ∧ G.indepNum + 1 ≤ n := by
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨j, hij⟩ := linear_exists_neighbor hG i
  have hsingle : G.IsIndepSet ({i} : Finset (Fin n)) := by simp
  refine ⟨by simpa using hsingle.card_le_indepNum, ?_⟩
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hproper : s ⊂ univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, ?_⟩
    intro he
    exact (hs.1 (he ▸ mem_univ i) (he ▸ mem_univ j) hij.ne) hij
  have hcard := card_lt_card hproper
  simpa [hs.2, Nat.succ_le_iff] using hcard

/-- Turns taken by neither endpoint. -/
def outside {n : ℕ} (w : List (Fin n)) (i j : Fin n) : Finset (Fin w.length) :=
  univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j)

private theorem linear_arc_weight_le {n : ℕ} (w : List (Fin n)) (a b : Fin n)
    (harc : ∀ hX : (turnsOf w b).Nonempty,
      (F w b : ℤ) - F w a + Lam w 1 a b ≤ cval w ((turnsOf w b).max' hX)) :
    F w b ≤ F w a + w.length := by
  by_cases hb : (turnsOf w b).Nonempty
  · have h := harc hb
    have hl : 0 ≤ Lam w 1 a b := by
      apply sum_nonneg
      intro t _
      rw [liftGain, sub_nonneg]
      exact le_sup' (f := walk w 1 a b) (mem_Icc.mpr ⟨le_rfl, t.isLt⟩)
    have hc : cval w ((turnsOf w b).max' hb) ≤ w.length := Nat.sub_le _ _
    omega
  · simp [F, not_nonempty_iff_eq_empty.mp hb]

private theorem linear_total_weights {n : ℕ} (w : List (Fin n)) :
    (∑ t, cval w t) * 2 = w.length * (w.length + 1) := by
  let m := w.length
  change (∑ t : Fin m, (m - t.val)) * 2 = m * (m + 1)
  rw [Fin.sum_univ_eq_sum_range (fun t => m - t) m]
  have he : (∑ t ∈ range m, (m - t)) = ∑ t ∈ range m, (t + 1) := by
    rw [← sum_range_reflect (fun t => m - t)]
    apply sum_congr rfl
    intro t ht
    have := mem_range.mp ht
    omega
  rw [he, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, add_mul,
    sum_range_id_mul_two]
  cases m with
  | zero => decide
  | succ m => simp; ring

private theorem linear_triangular_le_sum (s : Finset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    s.card * (s.card + 1) ≤ 2 * (∑ x ∈ s, x) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have han : a ∉ s := fun ha => (lt_irrefl a) (hmax a ha)
    have hap := hs a (mem_insert_self _ _)
    have hsp (x : ℕ) (hx : x ∈ s) : 0 < x := hs x (mem_insert_of_mem hx)
    have hsub : s ⊆ Icc 1 (a - 1) := by
      intro x hx
      exact mem_Icc.mpr ⟨hsp x hx, Nat.le_sub_one_of_lt (hmax x hx)⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hsize : s.card + 1 ≤ a := by omega
    have hsum := ih hsp
    rw [card_insert_of_notMem han, sum_insert han]
    calc
      _ = s.card * (s.card + 1) + 2 * (s.card + 1) := by ring
      _ ≤ _ := by omega

private theorem linear_card_weight_le {n : ℕ} (w : List (Fin n)) (s : Finset (Fin w.length)) :
    s.card * (s.card + 1) ≤ 2 * (∑ t ∈ s, cval w t) := by
  have hinj : Function.Injective (cval w) := by
    intro a b h
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    change w.length - a.val = w.length - b.val at h
    omega
  have h := linear_triangular_le_sum (s.image (cval w)) (by
    intro x hx
    obtain ⟨t, _, rfl⟩ := mem_image.mp hx
    exact Nat.sub_pos_of_lt t.isLt)
  rwa [card_image_of_injective _ hinj, sum_image (fun _ _ _ _ h => hinj h)] at h

/-- For an edge in a component of size at least three, a universal word of length
at least 160 spends strictly more than three seventeenths of its turns outside the edge. -/
theorem linear_edge_outside_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ v, 3 ≤ (G.connectedComponentMk v).supp.ncard) {w : List (Fin n)}
    (hexact : Universal G w ↔ ∀ a b, G.Adj a b → ∀ hX : (turnsOf w b).Nonempty,
      (F w b : ℤ) - F w a + Lam w 1 a b ≤ cval w ((turnsOf w b).max' hX))
    (hw : Universal G w) (hm : 160 ≤ w.length) {i j : Fin n} (hij : G.Adj i j) :
    3 * w.length < 17 * (outside w i j).card := by
  let m := w.length
  let s := turnsOf w i ∪ turnsOf w j
  let q := s.card
  let V := ∑ t ∈ outside w i j, cval w t
  let P := F w i + F w j
  have hd : Disjoint (turnsOf w i) (turnsOf w j) := by
    rw [disjoint_left]
    intro t hi hj
    exact hij.ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have hout : outside w i j = univ \ s := by
    ext t
    simp [outside, s, turnsOf, not_or]
  have hcount : (outside w i j).card + q = m := by
    rw [hout]
    simpa [q, m] using card_sdiff_add_card_eq_card (subset_univ s)
  have hsum : ∑ t ∈ s, cval w t = P := sum_union hd
  have htotal : (V + P) * 2 = m * (m + 1) := by
    have hsplit : V + P = ∑ t, cval w t := by
      dsimp only [V]
      rw [hout, ← hsum, sum_sdiff (subset_univ s)]
    rw [hsplit, linear_total_weights]
  have hf (a b : Fin n) (hab : G.Adj a b) : F w b ≤ F w a + m :=
    linear_arc_weight_le w a b (hexact.mp hw a b hab)
  obtain ⟨k, hki, hkj, hk⟩ := linear_exists_third_neighbor hG hij
  have hkV : F w k ≤ V := by
    apply sum_le_sum_of_subset (f := cval w)
    intro t ht
    have he := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, he ▸ ⟨hki, hkj⟩⟩
  have hendpoints : P ≤ 2 * V + 3 * m := by
    dsimp only [P]
    rcases hk with hik | hjk
    · have h₁ := hf k i hik.symm
      have h₂ := hf i j hij
      omega
    · have h₁ := hf k j hjk.symm
      have h₂ := hf j i hij.symm
      omega
  have hmin : q * (q + 1) ≤ 2 * P := by
    simpa only [hsum] using linear_card_weight_le w s
  have hquad : 3 * q * (q + 1) ≤ 2 * (m * (m + 1)) + 6 * m := by
    calc
      _ = 3 * (q * (q + 1)) := by ring
      _ ≤ _ := by omega
  have hsmall : 17 * q < 14 * m := by
    by_contra! h
    have hmul : (14 * m) * (14 * m + 17) ≤ (17 * q) * (17 * (q + 1)) :=
      Nat.mul_le_mul h (by omega)
    have hscaled := Nat.mul_le_mul_left (17 ^ 2) hquad
    have hcancel : m * (10 * m) ≤ m * 1598 := by
      ring_nf at hmul hscaled ⊢
      omega
    have hm' : 160 ≤ m := hm
    have hle := le_of_mul_le_mul_left hcancel (by omega : 0 < m)
    omega
  change 3 * m < 17 * (outside w i j).card
  omega

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

/-- Number of turns taken by `a` in the last `l` positions. -/
def suffixCount {n : ℕ} (w : List (Fin n)) (a : Fin n) (l : ℕ) : ℕ :=
  ((turnsOf w a).filter fun t => w.length - l ≤ t.val).card

/-- The two pair-budget conclusions at `h = 1` for an ordered edge. -/
abbrev LinearPairBudget {n : ℕ} (w : List (Fin n)) (i j : Fin n) : Prop :=
  (turnsOf w i).Nonempty → (turnsOf w j).Nonempty →
    (∑ g ∈ outside w i j, (liftGain w 1 i j g + liftGain w 1 j i g) ≤
      ((∑ t ∈ lastTurns w 1 i, cval w t) + ∑ t ∈ lastTurns w 1 j, cval w t : ℕ)) ∧
    ∀ g y : Fin w.length, w.get g ≠ i → w.get g ≠ j → g < y → (w.get y = i ∨ w.get y = j) →
      (∀ t, g < t → t < y → w.get t ≠ i ∧ w.get t ≠ j) →
      y ∉ lastTurns w 1 i → y ∉ lastTurns w 1 j →
      1 ≤ liftGain w 1 i j g + liftGain w 1 j i g

namespace LinearSuffix

variable {n : ℕ} {w : List (Fin n)} {i j : Fin n}

private def prefixCard {m : ℕ} (S : Finset (Fin m)) (s : ℕ) : ℕ :=
  (S.filter fun t => t.val < s).card

private def suffixCard {m : ℕ} (S : Finset (Fin m)) (s : ℕ) : ℕ :=
  (S.filter fun t => s ≤ t.val).card

private theorem cut_partition {m : ℕ} (S : Finset (Fin m)) (s : ℕ) :
    prefixCard S s + suffixCard S s = S.card := by
  simpa only [prefixCard, suffixCard, not_lt] using
    card_filter_add_card_filter_not (s := S) (fun t : Fin m => t.val < s)

private theorem suffix_univ {m s : ℕ} (hs : s < m) :
    suffixCard (univ : Finset (Fin m)) s = m - s := by
  unfold suffixCard
  rw [show (univ.filter fun t : Fin m => s ≤ t.val) = Ici (⟨s, hs⟩ : Fin m) by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_Ici, Fin.le_def]]
  exact Fin.card_Ici _

private theorem suffix_partition (hij : i ≠ j) {l : ℕ} (hl : l ≤ w.length) (hlpos : 0 < l) :
    prefixCard (outside w i j) (w.length - l) + l =
      (outside w i j).card + suffixCount w i l + suffixCount w j l := by
  let s := w.length - l
  let S := univ.filter (fun t : Fin w.length => s ≤ t.val)
  let I := (turnsOf w i).filter (fun t => s ≤ t.val)
  let J := (turnsOf w j).filter (fun t => s ≤ t.val)
  let O := (outside w i j).filter (fun t => s ≤ t.val)
  have hIJ : Disjoint I J := by
    rw [disjoint_left]
    intro t hi hj
    have hi' := (mem_filter.mp (mem_filter.mp hi).1).2
    have hj' := (mem_filter.mp (mem_filter.mp hj).1).2
    exact hij (hi'.symm.trans hj')
  have hO : O = S \ (I ∪ J) := by
    ext t
    simp only [O, S, I, J, outside, turnsOf, mem_sdiff, mem_union, mem_filter, mem_univ,
      true_and]
    tauto
  have hsub : I ∪ J ⊆ S := by
    intro t ht
    rcases mem_union.mp ht with ht | ht <;> exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
  have htail := card_sdiff_add_card_eq_card hsub
  rw [← hO, card_union_of_disjoint hIJ] at htail
  have hS : S.card = l := (suffix_univ (show s < w.length by dsimp [s]; omega)).trans
    (by dsimp [s]; omega)
  have hsplit := cut_partition (outside w i j) s
  change prefixCard (outside w i j) s + O.card = _ at hsplit
  change prefixCard (outside w i j) s + l = (outside w i j).card + I.card + J.card
  omega

-- The last-turn and walk calculations used by DichotomyBound.
private theorem lastTurns_one (a : Fin n) (ha : (turnsOf w a).Nonempty) :
    lastTurns w 1 a = {(turnsOf w a).max' ha} := by
  ext t
  simp only [lastTurns, mem_filter, mem_singleton, Nat.lt_one_iff, card_eq_zero]
  constructor
  · rintro ⟨ht, hlast⟩
    apply le_antisymm (le_max' _ _ ht)
    by_contra! ht'
    have hm : (turnsOf w a).max' ha ∈ (turnsOf w a).filter (t < ·) :=
      mem_filter.mpr ⟨max'_mem _ _, ht'⟩
    rw [hlast] at hm
    exact notMem_empty _ hm
  · rintro rfl
    refine ⟨max'_mem _ _, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_filter.mp hx).2.not_ge (le_max' _ _ (mem_filter.mp hx).1)

private theorem walk_eq (hij : i ≠ j) (s : ℕ) :
    walk w 1 i j s = (prefixCard (turnsOf w j \ lastTurns w 1 j) s : ℤ) -
      prefixCard (turnsOf w i) s := by
  let A := univ.filter (fun t : Fin w.length => t.val < s)
  let R := turnsOf w j \ lastTurns w 1 j
  let P := turnsOf w i
  have hR : A.filter (· ∈ R) = R.filter (fun t : Fin w.length => t.val < s) := by
    ext t
    simp [A, and_comm]
  have hP : A.filter (· ∈ P) = P.filter (fun t : Fin w.length => t.val < s) := by
    ext t
    simp [A, and_comm]
  change ∑ t ∈ A, eps w 1 i j t = (prefixCard R s : ℤ) - prefixCard P s
  calc
    _ = ∑ t ∈ A, ((if t ∈ R then (1 : ℤ) else 0) - (if t ∈ P then 1 else 0)) := by
      apply sum_congr rfl
      intro t _
      by_cases hi : w.get t = i
      · simp only [eps, R, P, mem_sdiff, turnsOf, mem_filter, mem_univ, true_and, hi, hij,
          if_true, if_false, false_and, zero_sub]
      · simp only [eps, R, P, mem_sdiff, turnsOf, mem_filter, mem_univ, true_and, hi,
          if_false, sub_zero]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_filter, ← sum_filter, hR, hP]
      simp [prefixCard]

private theorem suffix_mem {a : Fin n} {s : ℕ} (h : 0 < suffixCard (turnsOf w a) s) :
    ∃ t ∈ turnsOf w a, s ≤ t.val := by
  obtain ⟨t, ht⟩ := card_pos.mp h
  exact ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩

private theorem cut_le_last {a : Fin n} {s : ℕ} (h : 0 < suffixCard (turnsOf w a) s)
    (ha : (turnsOf w a).Nonempty) : s ≤ ((turnsOf w a).max' ha).val := by
  obtain ⟨t, ht, hst⟩ := suffix_mem h
  exact hst.trans (le_max' _ _ ht)

private theorem prefix_trim (a : Fin n) (s : ℕ) :
    prefixCard (turnsOf w a \ lastTurns w 1 a) s ≤ prefixCard (turnsOf w a) s ∧
    prefixCard (turnsOf w a) s ≤ prefixCard (turnsOf w a \ lastTurns w 1 a) s + 1 := by
  let S := (turnsOf w a).filter (fun t => t.val < s)
  let D := lastTurns w 1 a
  have hD : D.card ≤ 1 := by
    by_cases ha : (turnsOf w a).Nonempty
    · simp [D, lastTurns_one a ha]
    · simp [D, lastTurns, not_nonempty_iff_eq_empty.mp ha]
  have he : (turnsOf w a \ D).filter (fun t => t.val < s) = S \ (S ∩ D) := by
    ext t
    simp only [S, mem_filter, mem_sdiff, mem_inter]
    tauto
  unfold prefixCard
  rw [he]
  change (S \ (S ∩ D)).card ≤ S.card ∧ S.card ≤ (S \ (S ∩ D)).card + 1
  have hsplit := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := S) (s₂ := D))
  have hremoved := (card_le_card (inter_subset_right (s₁ := S) (s₂ := D))).trans hD
  omega

private theorem prefix_trim_le_one {a : Fin n} {s : ℕ} (h : suffixCard (turnsOf w a) s ≤ 1) :
    prefixCard (turnsOf w a) s + suffixCard (turnsOf w a) s ≤
      prefixCard (turnsOf w a \ lastTurns w 1 a) s + 1 := by
  by_cases hpos : 0 < suffixCard (turnsOf w a) s
  · obtain ⟨t, ht, _⟩ := suffix_mem hpos
    have ha : (turnsOf w a).Nonempty := ⟨t, ht⟩
    have hlast := cut_le_last hpos ha
    have he : (turnsOf w a \ lastTurns w 1 a).filter (fun g => g.val < s) =
        (turnsOf w a).filter (fun g => g.val < s) := by
      ext g
      simp only [lastTurns_one a ha, mem_filter, mem_sdiff, mem_singleton]
      exact ⟨fun hg => ⟨hg.1.1, hg.2⟩, fun hg => ⟨⟨hg.1, fun e => by
        subst g
        exact (Nat.not_lt_of_ge hlast) hg.2⟩, hg.2⟩⟩
    simp only [prefixCard, he]
    omega
  · have htrim := (prefix_trim (w := w) a s).2
    omega

private theorem lift_nonneg (a b : Fin n) (g : Fin w.length) : 0 ≤ liftGain w 1 a b g := by
  rw [liftGain, sub_nonneg]
  exact le_sup' (f := walk w 1 a b) (mem_Icc.mpr ⟨le_rfl, g.isLt⟩)

private theorem cut_charge_le_one (hij : i ≠ j) (g : Fin w.length) {s : ℕ}
    (hgs : g.val < s) (hs : s ≤ w.length) (hj : suffixCard (turnsOf w j) s ≤ 1) :
    (suffixCard (turnsOf w i) s : ℤ) - 2 ≤ liftGain w 1 i j g + liftGain w 1 j i g := by
  have hcut : walk w 1 i j s - walk w 1 i j (g.val + 1) ≤ liftGain w 1 i j g := by
    unfold liftGain
    exact sub_le_sub_right (le_sup' (f := walk w 1 i j) (mem_Icc.mpr ⟨hgs, hs⟩)) _
  have hend : walk w 1 j i w.length - walk w 1 j i (g.val + 1) ≤ liftGain w 1 j i g := by
    unfold liftGain
    exact sub_le_sub_right (le_sup' (f := walk w 1 j i) (mem_Icc.mpr ⟨g.isLt, le_rfl⟩)) _
  rw [walk_eq hij, walk_eq hij] at hcut
  rw [walk_eq hij.symm, walk_eq hij.symm] at hend
  have hi := cut_partition (turnsOf w i) s
  have hj' := cut_partition (turnsOf w j) s
  have hfull (a : Fin n) : prefixCard (turnsOf w a) w.length = (turnsOf w a).card := by
    simp [prefixCard]
  have htrim_i_end := (prefix_trim (w := w) i w.length).2
  have htrim_j_cut := prefix_trim_le_one hj
  have htrim_i_g := (prefix_trim (w := w) i (g.val + 1)).1
  have htrim_j_g := (prefix_trim (w := w) j (g.val + 1)).1
  rw [hfull j] at hend
  rw [hfull i] at htrim_i_end
  omega

private theorem sum_prefix_charges {s : ℕ} {k : ℤ}
    (hk : ∀ g ∈ outside w i j, g.val < s → k ≤ liftGain w 1 i j g + liftGain w 1 j i g) :
    (prefixCard (outside w i j) s : ℤ) * k ≤
      ∑ g ∈ outside w i j, (liftGain w 1 i j g + liftGain w 1 j i g) := by
  let E := (outside w i j).filter (fun g => g.val < s)
  calc
    _ = ∑ _ ∈ E, k := by simp [prefixCard, E]
    _ ≤ ∑ g ∈ E, (liftGain w 1 i j g + liftGain w 1 j i g) :=
      sum_le_sum fun g hg => hk g (mem_filter.mp hg).1 (mem_filter.mp hg).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun g _ _ => add_nonneg (lift_nonneg i j g) (lift_nonneg j i g))

private theorem suffix_nonempty {a : Fin n} {l : ℕ} (h : 0 < suffixCount w a l) :
    (turnsOf w a).Nonempty := by
  obtain ⟨t, ht, _⟩ := suffix_mem (show 0 < suffixCard (turnsOf w a) (w.length - l) from h)
  exact ⟨t, ht⟩

private theorem last_cost_le {a : Fin n} {l : ℕ} (hl : l ≤ w.length)
    (h : 0 < suffixCount w a l) (ha : (turnsOf w a).Nonempty) :
    cval w ((turnsOf w a).max' ha) ≤ l := by
  have ht := cut_le_last (show 0 < suffixCard (turnsOf w a) (w.length - l) from h) ha
  unfold cval
  omega

-- As in TerminalDeficit, choose the first endpoint after `g` by taking a minimum.
private theorem first_endpoint (g q : Fin w.length) (hgq : g < q)
    (hq : w.get q = i ∨ w.get q = j) :
    ∃ y : Fin w.length, g < y ∧ (w.get y = i ∨ w.get y = j) ∧
      ∀ t : Fin w.length, g < t → (w.get t = i ∨ w.get t = j) → y ≤ t := by
  let Y := univ.filter fun t : Fin w.length => g < t ∧ (w.get t = i ∨ w.get t = j)
  have hqY : q ∈ Y := mem_filter.mpr ⟨mem_univ _, hgq, hq⟩
  let y := Y.min' ⟨q, hqY⟩
  obtain ⟨hgy, hy⟩ := (mem_filter.mp (min'_mem Y ⟨q, hqY⟩)).2
  exact ⟨y, hgy, hy, fun t hgt ht => min'_le Y t (mem_filter.mpr ⟨mem_univ _, hgt, ht⟩)⟩

private theorem cval_lt_F {a : Fin n} (h : 1 < (turnsOf w a).card)
    {t : Fin w.length} (ht : t ∈ turnsOf w a) : cval w t < F w a := by
  have hpos : 0 < ((turnsOf w a).erase t).card := by rw [card_erase_of_mem ht]; omega
  obtain ⟨u, hu⟩ := card_pos.mp hpos
  have hle := single_le_sum (f := cval w) (fun _ _ => Nat.zero_le _) hu
  have hu_pos : 0 < cval w u := Nat.sub_pos_of_lt u.isLt
  have hsum := sum_erase_add (turnsOf w a) (cval w) ht
  unfold F
  omega

end LinearSuffix

open LinearSuffix in
/-- An edge cannot have two turns at each endpoint in a suffix with enough outside turns. -/
theorem linear_suffix_two_busy {n : ℕ} {w : List (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (pair_budget : LinearPairBudget w i j) {l : ℕ} (hl : l ≤ w.length)
    (houtside : 3 * (l - 1) ≤ (outside w i j).card) :
    ¬ (2 ≤ suffixCount w i l ∧ 2 ≤ suffixCount w j l) := by
  rintro ⟨hi, hj⟩
  let s := w.length - l
  have hlpos : 0 < l := by
    by_contra! h
    have he : l = 0 := by omega
    subst l
    have hnone : (turnsOf w i).filter (fun t => w.length ≤ t.val) = ∅ :=
      filter_false_of_mem fun t _ => t.isLt.not_ge
    simp [suffixCount, hnone] at hi
  have hcount := suffix_partition hij hl hlpos
  have hipos : 0 < suffixCount w i l := by omega
  have hjpos : 0 < suffixCount w j l := by omega
  have hi' := suffix_nonempty hipos
  have hj' := suffix_nonempty hjpos
  obtain ⟨hbudget, hstep⟩ := pair_budget hi' hj'
  rw [lastTurns_one i hi', lastTurns_one j hj', sum_singleton, sum_singleton,
    Nat.cast_add] at hbudget
  have hcharge (g : Fin w.length) (hg : g ∈ outside w i j) (hgs : g.val < s) :
      1 ≤ liftGain w 1 i j g + liftGain w 1 j i g := by
    have hgi := (mem_filter.mp hg).2.1
    have hgj := (mem_filter.mp hg).2.2
    obtain ⟨q, hqi, hqs⟩ := suffix_mem (show 0 < suffixCard (turnsOf w i) s from hipos)
    obtain ⟨y, hgy, hy, hmin⟩ := first_endpoint g q (hgs.trans_le hqs)
      (Or.inl (mem_filter.mp hqi).2 : w.get q = i ∨ w.get q = j)
    have hmiddle (t : Fin w.length) (hgt : g < t) (hty : t < y) :
        w.get t ≠ i ∧ w.get t ≠ j := not_or.mp fun ht => hty.not_ge (hmin t hgt ht)
    have hkeep (a : Fin n) (ha : a = i ∨ a = j) (hca : 2 ≤ suffixCount w a l)
        (hne : (turnsOf w a).Nonempty) : y ∉ lastTurns w 1 a := by
      rw [lastTurns_one a hne, mem_singleton]
      intro hymax
      have he {t : Fin w.length} (ht : t ∈ (turnsOf w a).filter (fun t => s ≤ t.val)) :
          y = t := by
        obtain ⟨hta, hts⟩ := mem_filter.mp ht
        exact le_antisymm (hmin t (hgs.trans_le hts) ((mem_filter.mp hta).2 ▸ ha))
          (hymax ▸ le_max' _ _ hta)
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hca
      exact huv ((he hu).symm.trans (he hv))
    exact hstep g y hgi hgj hgy hy hmiddle (hkeep i (.inl rfl) hi hi') (hkeep j (.inr rfl) hj hj')
  have hlower := (sum_prefix_charges (s := s) hcharge).trans hbudget
  simp only [mul_one] at hlower
  have hci := last_cost_le hl hipos hi'
  have hcj := last_cost_le hl hjpos hj'
  change prefixCard (outside w i j) s + l = _ at hcount
  omega

open LinearSuffix in
/-- If the neighbor takes at most one suffix turn, the endpoint takes at most ten. -/
theorem linear_suffix_at_most_ten {n : ℕ} {w : List (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (exact_arc : ∀ hi : (turnsOf w i).Nonempty,
      (F w i : ℤ) - F w j + Lam w 1 j i ≤ cval w ((turnsOf w i).max' hi))
    (pair_budget : LinearPairBudget w i j) {l : ℕ} (hl : l ≤ w.length)
    (hm : w.length < 17 * l) (houtside : 3 * (l - 1) ≤ (outside w i j).card)
    (hj : suffixCount w j l ≤ 1) : suffixCount w i l ≤ 10 := by
  by_contra! hi
  let s := w.length - l
  have hcount := suffix_partition hij hl (show 0 < l by omega)
  have hi' := suffix_nonempty (show 0 < suffixCount w i l by omega)
  have hj' : (turnsOf w j).Nonempty := by
    by_contra h
    have hzero : F w j = 0 := by simp [F, not_nonempty_iff_eq_empty.mp h]
    have hlam : 0 ≤ Lam w 1 j i := sum_nonneg fun g _ => lift_nonneg j i g
    have hcard : suffixCount w i l ≤ (turnsOf w i).card := card_filter_le _ _
    have hlt := cval_lt_F (show 1 < (turnsOf w i).card by omega) (max'_mem _ hi')
    have harc := exact_arc hi'
    omega
  obtain ⟨hbudget, _⟩ := pair_budget hi' hj'
  rw [lastTurns_one i hi', lastTurns_one j hj', sum_singleton, sum_singleton,
    Nat.cast_add] at hbudget
  have hcharge (g : Fin w.length) (_ : g ∈ outside w i j) (hgs : g.val < s) :
      9 ≤ liftGain w 1 i j g + liftGain w 1 j i g := by
    have h := cut_charge_le_one hij g hgs (Nat.sub_le _ _) hj
    change (suffixCount w i l : ℤ) - 2 ≤ _ at h
    omega
  have hlower := (sum_prefix_charges (s := s) hcharge).trans hbudget
  have hci := last_cost_le hl (show 0 < suffixCount w i l by omega) hi'
  have hcj : cval w ((turnsOf w j).max' hj') ≤ w.length := Nat.sub_le _ _
  change prefixCard (outside w i j) s + l = _ at hcount
  omega

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

private theorem sum_suffixCount {n : ℕ} (w : List (Fin n)) (l : ℕ) (hl : l ≤ w.length) :
    ∑ a, suffixCount w a l = l := by
  let S : Finset (Fin w.length) := univ.filter (fun t => w.length - l ≤ t.val)
  have hS : S.card = l := by
    have hcomp : (univ : Finset (Fin w.length)) \ S =
        univ.filter (fun t : Fin w.length => t.val < w.length - l) := by
      ext t
      simp only [mem_sdiff, mem_univ, true_and, S, mem_filter, not_le]
    have hc : (univ.filter (fun t : Fin w.length => t.val < w.length - l)).card = w.length - l := by
      by_cases h : w.length - l < w.length
      · have he : univ.filter (fun t : Fin w.length => t.val < w.length - l) = Iio ⟨w.length - l, h⟩ := by
          ext t
          simp
          rfl
        rw [he, Fin.card_Iio]
      · have he : univ.filter (fun t : Fin w.length => t.val < w.length - l) = univ := by
          ext t
          have ht := t.isLt
          simp [show t.val < w.length - l by omega]
        rw [he, card_univ, Fintype.card_fin]
        omega
    have hsum := card_sdiff_add_card_eq_card (subset_univ S)
    rw [hcomp, hc, card_univ, Fintype.card_fin] at hsum
    omega
  have hf (a : Fin n) : (S.filter (fun t => w.get t = a)).card = suffixCount w a l := by
    congr 1
    ext t
    simp [S, turnsOf, and_comm]
  calc
    _ = ∑ a, (S.filter (fun t => w.get t = a)).card := sum_congr rfl (fun a _ => (hf a).symm)
    _ = S.card := by
      simpa only [mem_univ, filter_true] using
        sum_card_fiberwise_eq_card_filter S (univ : Finset (Fin n)) w.get
    _ = l := hS

private theorem linear_length_of_suffix {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hG : ∀ v, 3 ≤ (G.connectedComponentMk v).supp.ncard) (w : List (Fin n))
    (hw : Universal G w)
    (he : Universal G w ↔ ∀ a b, G.Adj a b → ∀ hX : (turnsOf w b).Nonempty,
      (F w b : ℤ) - F w a + Lam w 1 a b ≤ cval w ((turnsOf w b).max' hX))
    (h2 : ∀ l, 1 ≤ l → l ≤ w.length → ∀ i j, G.Adj i j → 3*(l-1) ≤ (outside w i j).card →
      2 ≤ suffixCount w i l → 2 ≤ suffixCount w j l → False)
    (h11 : ∀ l, 1 ≤ l → l ≤ w.length → w.length < 17*l → ∀ i j, G.Adj i j →
      3*(l-1) ≤ (outside w i j).card → suffixCount w j l ≤ 1 → 11 ≤ suffixCount w i l → False) :
    w.length < 17 * n + 153 * G.indepNum ∧ 17 * n + 153 * G.indepNum ≤ 170 * n - 153 := by
  have h3 := linear_three_le_vertices hn G hG
  obtain ⟨hlo, hhi⟩ := linear_indepNum_range hn hG
  refine ⟨?_, by omega⟩
  by_cases hm : w.length < 204
  · omega
  let l := w.length / 17 + 1
  have hl : 1 ≤ l := by omega
  have hlm : l ≤ w.length := by omega
  have hml : w.length < 17*l := by omega
  have hout {i j : Fin n} (hij : G.Adj i j) : 3*(l-1) ≤ (outside w i j).card := by
    have hh := linear_edge_outside_bound hG he hw (show 160 ≤ w.length by omega) hij
    omega
  let I : Finset (Fin n) := univ.filter (fun a => 2 ≤ suffixCount w a l)
  have hI : G.IsIndepSet (I : Set (Fin n)) := by
    intro a ha b hb _ hab
    exact h2 l hl hlm a b hab (hout hab) (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hcard : I.card ≤ G.indepNum := hI.card_le_indepNum
  have hcount (a : Fin n) : suffixCount w a l ≤ 10 := by
    by_contra! h
    obtain ⟨b, hab⟩ := linear_exists_neighbor hG a
    have hb : suffixCount w b l ≤ 1 := by
      by_contra! hb
      exact h2 l hl hlm a b hab (hout hab) (by omega) (by omega)
    exact h11 l hl hlm hml a b hab (hout hab) hb (by omega)
  have hsum : l ≤ n + 9 * I.card := calc
    _ = ∑ a, suffixCount w a l := (sum_suffixCount w l hlm).symm
    _ ≤ ∑ a, (1 + if a ∈ I then 9 else 0) := by
      apply sum_le_sum
      intro a _
      by_cases ha : a ∈ I
      · simpa [ha] using hcount a
      · have hn2 : ¬2 ≤ suffixCount w a l := by simpa [I] using ha
        simpa [ha] using (show suffixCount w a l ≤ 1 by omega)
    _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  omega

private theorem linear_defect_nonpos {n : ℕ} (G : SimpleGraph (Fin n))
    (w : List (Fin n)) (hu : Universal G w) {i j : Fin n} (hij : G.Adj i j)
    (hj : (turnsOf w j).Nonempty) : maxDefect w 1 i j ≤ 0 := by
  classical
  rw [maxDefect, sup'_le_iff]
  intro σ _
  let s := bundle σ (turnFn w) j
  have hs : s.Nonempty := hj.image _
  have hspos := hs.card_pos
  rw [efhxDefect, sub_nonpos, sup'_le_iff]
  intro u hu'
  change u ∈ s.powersetCard (s.card - min 1 s.card) at hu'
  obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hu'
  have hd : (s \ u).card = 1 := by
    rw [card_sdiff_of_subset hsub, hc]
    omega
  obtain ⟨g, hg⟩ := card_eq_one.mp hd
  have hgs : g ∈ s := (mem_sdiff.mp (by rw [hg]; exact mem_singleton_self g)).1
  rw [← Finset.sdiff_sdiff_eq_self hsub, hg]
  exact_mod_cast hu σ i j hij g hgs

end AnholcerEtAl2026

open AnholcerEtAl2026 Finset

theorem solution
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (hG : ∀ v, 3 ≤ (G.connectedComponentMk v).supp.ncard) (w : List (Fin n))
    (hw : Universal G w) :
    w.length < 17 * n + 153 * G.indepNum ∧ 17 * n + 153 * G.indepNum ≤ 170 * n - 153 := by
  have harc := (universal_iff_exact G w).mp hw
  have hpair {i j : Fin n} (hij : G.Adj i j) : LinearPairBudget w i j := by
    intro hi hj
    exact pair_budget w i j hij.ne hi hj 1 (linear_defect_nonpos G w hw hij hj)
      (linear_defect_nonpos G w hw hij.symm hi)
  apply linear_length_of_suffix hn G hG w hw (universal_iff_exact G w)
  · intro l _ hl i j hij hout hi hj
    exact linear_suffix_two_busy hij.ne (hpair hij) hl hout ⟨hi,hj⟩
  · intro l _ hl hm i j hij hout hj hi
    have h := linear_suffix_at_most_ten hij.ne (harc j i hij.symm) (hpair hij) hl hm hout hj
    omega
