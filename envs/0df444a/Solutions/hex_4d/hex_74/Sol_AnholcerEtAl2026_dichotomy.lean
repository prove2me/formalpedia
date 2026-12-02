-- Prove2me | solution 1 for AnholcerEtAl2026.dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:43:16.609059+00:00
-- url     : https://prove2.me/submissions/655bef1c-7e22-4705-b5aa-926b4f8c4abd

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Theorems.hex_17.hex_7c.Thm_AnholcerEtAl2026_exact_defect
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Theorems.hex_d3.hex_35.Thm_AnholcerEtAl2026_pair_budget
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import Mathlib.Data.List.TFAE
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.TFAE

namespace AnholcerEtAl2026
open Finset

private theorem bound_lastTurns_one {n : ℕ} (w : List (Fin n)) (j : Fin n)
    (h : (turnsOf w j).Nonempty) : lastTurns w 1 j = {(turnsOf w j).max' h} := by
  ext t
  simp only [lastTurns, mem_filter, mem_singleton, Nat.lt_one_iff, card_eq_zero]
  constructor
  · rintro ⟨ht, hlast⟩
    apply le_antisymm (le_max' _ _ ht)
    by_contra! ht'
    have hm : (turnsOf w j).max' h ∈ (turnsOf w j).filter (t < ·) :=
      mem_filter.mpr ⟨max'_mem _ _, ht'⟩
    rw [hlast] at hm
    exact notMem_empty _ hm
  · rintro rfl
    refine ⟨max'_mem _ _, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_filter.mp hx).2.not_ge (le_max' _ _ (mem_filter.mp hx).1)

private theorem bound_lift_nonneg {n : ℕ} (w : List (Fin n))
    (i j : Fin n) (t : Fin w.length) : 0 ≤ liftGain w 1 i j t := by
  rw [liftGain, sub_nonneg]
  exact le_sup' (f := walk w 1 i j) (mem_Icc.mpr ⟨le_rfl, t.isLt⟩)

private def bound_prefixCard {m : ℕ} (S : Finset (Fin m)) (y : ℕ) : ℕ :=
  (S.filter fun t => t.val < y).card

private def bound_suffixCard {m : ℕ} (S : Finset (Fin m)) (s : ℕ) : ℕ :=
  (S.filter fun t => s ≤ t.val).card

private theorem bound_cut_partition {m : ℕ} (S : Finset (Fin m)) (s : ℕ) :
    bound_prefixCard S s + bound_suffixCard S s = S.card := by
  simpa only [bound_prefixCard, bound_suffixCard, not_lt] using
    card_filter_add_card_filter_not (s := S) (fun t : Fin m => t.val < s)

private theorem bound_walk {n : ℕ} (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) (y : ℕ) :
    walk w 1 i j y = (bound_prefixCard (turnsOf w j \ lastTurns w 1 j) y : ℤ) -
      bound_prefixCard (turnsOf w i) y := by
  let A := univ.filter (fun t : Fin w.length => t.val < y)
  let R := turnsOf w j \ lastTurns w 1 j
  let P := turnsOf w i
  have hR : A.filter (· ∈ R) = R.filter (fun t : Fin w.length => t.val < y) := by
    ext t
    simp [A, and_comm]
  have hP : A.filter (· ∈ P) = P.filter (fun t : Fin w.length => t.val < y) := by
    ext t
    simp [A, and_comm]
  change ∑ t ∈ A, eps w 1 i j t = (bound_prefixCard R y : ℤ) - bound_prefixCard P y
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
      simp [bound_prefixCard]

private theorem bound_prefix_trim {n : ℕ} (w : List (Fin n)) (a : Fin n) (y : ℕ) :
    bound_prefixCard (turnsOf w a \ lastTurns w 1 a) y ≤ bound_prefixCard (turnsOf w a) y ∧
    bound_prefixCard (turnsOf w a) y ≤ bound_prefixCard (turnsOf w a \ lastTurns w 1 a) y + 1 := by
  let S := (turnsOf w a).filter (fun t => t.val < y)
  let D := lastTurns w 1 a
  have hD : D.card ≤ 1 := by
    by_cases ha : (turnsOf w a).Nonempty
    · simp [D, bound_lastTurns_one w a ha]
    · simp [D, lastTurns, not_nonempty_iff_eq_empty.mp ha]
  have he : (turnsOf w a \ D).filter (fun t => t.val < y) = S \ (S ∩ D) := by
    ext t
    simp only [S, mem_filter, mem_sdiff, mem_inter]
    tauto
  unfold bound_prefixCard
  rw [he]
  change (S \ (S ∩ D)).card ≤ S.card ∧ S.card ≤ (S \ (S ∩ D)).card + 1
  have hsplit := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := S) (s₂ := D))
  have hremoved := (card_le_card (inter_subset_right (s₁ := S) (s₂ := D))).trans hD
  omega

private theorem cut_charge {n : ℕ} (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (g : Fin w.length) (s : ℕ) (hgs : g.val < s) (hs : s ≤ w.length) :
    (bound_suffixCard (turnsOf w i) s : ℤ) - bound_suffixCard (turnsOf w j) s - 2 ≤
      liftGain w 1 i j g + liftGain w 1 j i g := by
  have hcut : walk w 1 i j s - walk w 1 i j (g.val + 1) ≤ liftGain w 1 i j g := by
    unfold liftGain
    exact sub_le_sub_right (le_sup' (f := walk w 1 i j) (mem_Icc.mpr ⟨hgs, hs⟩)) _
  have hend : walk w 1 j i w.length - walk w 1 j i (g.val + 1) ≤ liftGain w 1 j i g := by
    unfold liftGain
    exact sub_le_sub_right (le_sup' (f := walk w 1 j i) (mem_Icc.mpr ⟨g.isLt, le_rfl⟩)) _
  rw [bound_walk w hij, bound_walk w hij] at hcut
  rw [bound_walk w hij.symm, bound_walk w hij.symm] at hend
  have hi := bound_cut_partition (turnsOf w i) s
  have hj := bound_cut_partition (turnsOf w j) s
  have hfull (a : Fin n) : bound_prefixCard (turnsOf w a) w.length = (turnsOf w a).card := by
    simp [bound_prefixCard]
  have htrim_i_end := (bound_prefix_trim w i w.length).2
  have htrim_j_cut := (bound_prefix_trim w j s).2
  have htrim_i_g := (bound_prefix_trim w i (g.val + 1)).1
  have htrim_j_g := (bound_prefix_trim w j (g.val + 1)).1
  rw [hfull j] at hend
  rw [hfull i] at htrim_i_end
  omega

private def bound_outside {n : ℕ} (w : List (Fin n)) (i j : Fin n) : Finset (Fin w.length) :=
  univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j)

private theorem bound_turn_partition {n : ℕ} (w : List (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (∑ t, cval w t) = (∑ t ∈ bound_outside w i j, cval w t) + (F w i + F w j) := by
  have hd : Disjoint (turnsOf w i) (turnsOf w j) := by
    rw [disjoint_left]
    intro t hi hj
    exact hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  have he : bound_outside w i j = univ \ (turnsOf w i ∪ turnsOf w j) := by
    ext t
    simp [bound_outside, turnsOf, not_or]
  rw [F, F, ← sum_union hd, he, sum_sdiff (subset_univ _)]

private theorem bound_total_weights (m : ℕ) :
    (∑ t ∈ range m, (m - t)) * 2 = m * (m + 1) := by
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

private theorem many_outside_turns {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n))
    (hK2 : ¬ HasK2Component G)
    (harc : ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
      (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX))
    {i j : Fin n} (hij : G.Adj i j) : w.length ≤ 6 * (bound_outside w i j).card + 5 := by
  by_cases hm : 0 < w.length
  · have hf (a b : Fin n) (hab : G.Adj a b) : F w b ≤ F w a + w.length := by
      by_cases hb : (turnsOf w b).Nonempty
      · have h := harc a b hab hb
        have hl : 0 ≤ Lam w 1 a b := sum_nonneg (fun t _ => bound_lift_nonneg w a b t)
        have hc : cval w ((turnsOf w b).max' hb) ≤ w.length := Nat.sub_le _ _
        omega
      · simp [F, not_nonempty_iff_eq_empty.mp hb]
    let O := ∑ t ∈ bound_outside w i j, cval w t
    have hk : (∃ k, G.Adj i k ∧ k ≠ j) ∨ ∃ k, G.Adj j k ∧ k ≠ i := by
      by_contra! h
      exact hK2 ⟨i, j, hij, h.1, h.2⟩
    have hkO (k : Fin n) (hki : k ≠ i) (hkj : k ≠ j) : F w k ≤ O := by
      apply sum_le_sum_of_subset (f := cval w)
      intro t ht
      have he := (mem_filter.mp ht).2
      exact mem_filter.mpr ⟨mem_univ _, he ▸ ⟨hki, hkj⟩⟩
    have hendpoints : F w i + F w j ≤ 2 * O + 3 * w.length := by
      rcases hk with ⟨k, hik, hkj⟩ | ⟨k, hjk, hki⟩
      · have h₁ := hkO k hik.ne.symm hkj
        have h₂ := hf k i hik.symm
        have h₃ := hf i j hij
        omega
      · have h₁ := hkO k hki hjk.ne.symm
        have h₂ := hf k j hjk.symm
        have h₃ := hf j i hij.symm
        omega
    have hO : O ≤ (bound_outside w i j).card * w.length := by
      calc
        _ ≤ ∑ _ ∈ bound_outside w i j, w.length := sum_le_sum (fun _ _ => Nat.sub_le _ _)
        _ = _ := by simp
    have hsum : (∑ t, cval w t) * 2 = w.length * (w.length + 1) := by
      change (∑ t : Fin w.length, (w.length - t.val)) * 2 = _
      rw [Fin.sum_univ_eq_sum_range (fun t => w.length - t) w.length]
      exact bound_total_weights w.length
    have htotal : (∑ t, cval w t) ≤ 3 * ((bound_outside w i j).card * w.length) + 3 * w.length := by
      rw [bound_turn_partition w hij.ne]
      change O + (F w i + F w j) ≤ _
      omega
    have hmul : w.length * (w.length + 1) ≤ w.length * (6 * (bound_outside w i j).card + 6) := by
      rw [← hsum]
      calc
        _ ≤ (3 * ((bound_outside w i j).card * w.length) + 3 * w.length) * 2 :=
          Nat.mul_le_mul_right 2 htotal
        _ = _ := by ring
    have hcancel := le_of_mul_le_mul_left hmul hm
    omega
  · omega

private theorem bound_suffix_univ {m s : ℕ} (hs : s < m) :
    bound_suffixCard (univ : Finset (Fin m)) s = m - s := by
  unfold bound_suffixCard
  rw [show (univ.filter fun t : Fin m => s ≤ t.val) = Ici (⟨s, hs⟩ : Fin m) by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_Ici, Fin.le_def]]
  exact Fin.card_Ici _

private theorem bound_suffix_pigeonhole {n : ℕ} (w : List (Fin n)) {s : ℕ}
    (hs : s < w.length) (hlen : 9 * n < w.length - s) :
    ∃ i, 10 ≤ bound_suffixCard (turnsOf w i) s := by
  let S := univ.filter (fun t : Fin w.length => s ≤ t.val)
  have hsum : (∑ a, bound_suffixCard (turnsOf w a) s) = w.length - s := calc
    _ = ∑ a, (S.filter (fun t => w.get t = a)).card := by
      apply sum_congr rfl
      intro a _
      rw [bound_suffixCard, turnsOf]
      congr 1
      ext t
      simp [S, and_comm]
    _ = S.card := by
      simpa only [mem_univ, filter_true] using sum_card_fiberwise_eq_card_filter S univ w.get
    _ = _ := bound_suffix_univ hs
  by_contra! h
  have hle : (∑ a, bound_suffixCard (turnsOf w a) s) ≤ 9 * n := calc
    _ ≤ ∑ _ : Fin n, 9 := sum_le_sum (fun a _ => Nat.le_of_lt_succ (h a))
    _ = _ := by simp [Nat.mul_comm]
  rw [hsum] at hle
  omega

private theorem bound_cval_lt_F {n : ℕ} (w : List (Fin n)) (a : Fin n)
    (hd : 1 < (turnsOf w a).card) (t : Fin w.length) (ht : t ∈ turnsOf w a) :
    cval w t < F w a := by
  have hpos : 0 < ((turnsOf w a).erase t).card := by
    rw [card_erase_of_mem ht]
    omega
  obtain ⟨u, hu⟩ := card_pos.mp hpos
  have hle := single_le_sum (f := cval w) (fun _ _ => Nat.zero_le _) hu
  have hu_pos : 0 < cval w u := Nat.sub_pos_of_lt u.isLt
  have hsum := sum_erase_add (turnsOf w a) (cval w) ht
  unfold F
  omega

/-- In the absence of an isolated vertex or a two-vertex component, every universal word has
length at most `432 * n + 83`. -/
theorem dichotomy_bound
    (exact_defect : ∀ {n : ℕ} (w : List (Fin n)) (i j : Fin n),
      i ≠ j → (turnsOf w j).Nonempty → ∀ h : ℕ,
      maxDefect w h i j =
        (F w j : ℤ) - F w i - (∑ t ∈ lastTurns w h j, cval w t : ℕ) + Lam w h i j)
    (universal_iff_exact : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)),
      Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
        (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX))
    (pair_budget : ∀ {n : ℕ} (w : List (Fin n)) (i j : Fin n),
      i ≠ j → (turnsOf w i).Nonempty → (turnsOf w j).Nonempty → ∀ h : ℕ,
      maxDefect w h i j ≤ 0 → maxDefect w h j i ≤ 0 →
      (∑ g ∈ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j),
          (liftGain w h i j g + liftGain w h j i g) ≤
        ((∑ t ∈ lastTurns w h i, cval w t + ∑ t ∈ lastTurns w h j, cval w t : ℕ) : ℤ)) ∧
      ∀ g y : Fin w.length, w.get g ≠ i → w.get g ≠ j → g < y → (w.get y = i ∨ w.get y = j) →
        (∀ s, g < s → s < y → w.get s ≠ i ∧ w.get s ≠ j) →
        y ∉ lastTurns w h i → y ∉ lastTurns w h j →
        1 ≤ liftGain w h i j g + liftGain w h j i g)
    {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n))
    (hnoIsolated : ∀ i, ∃ j, G.Adj i j) (hK2 : ¬ HasK2Component G) (hu : Universal G w) :
    w.length ≤ 432 * n + 83 := by
  let L := 9 * n + 1
  let s := w.length - L
  by_contra! hlong
  have hlarge : 48 * L + 35 < w.length := by dsimp [L]; omega
  have hs : s < w.length := by dsimp [s, L] at *; omega
  have hLs : w.length - s = L := by dsimp [s]; omega
  obtain ⟨i, hiCount⟩ := bound_suffix_pigeonhole w hs (by rw [hLs]; dsimp [L]; omega)
  obtain ⟨j, hij⟩ := hnoIsolated i
  let N (a : Fin n) := bound_suffixCard (turnsOf w a) s
  change 10 ≤ N i at hiCount
  have hne (a : Fin n) (ha : 0 < N a) : (turnsOf w a).Nonempty := by
    obtain ⟨t, ht⟩ := card_pos.mp ha
    exact ⟨t, (mem_filter.mp ht).1⟩
  have hi := hne i (by omega)
  have harc := (universal_iff_exact G w).mp hu
  have hj : (turnsOf w j).Nonempty := by
    by_contra hj
    have hzero : F w j = 0 := by simp [F, not_nonempty_iff_eq_empty.mp hj]
    have hex := harc j i hij.symm hi
    have hlam : 0 ≤ Lam w 1 j i := sum_nonneg (fun t _ => bound_lift_nonneg w j i t)
    have hcount : 1 < (turnsOf w i).card := by
      have h := card_filter_le (turnsOf w i) (fun t => s ≤ t.val)
      change N i ≤ (turnsOf w i).card at h
      omega
    have hlt := bound_cval_lt_F w i hcount _ (max'_mem _ hi)
    omega
  have hdef {a b : Fin n} (hab : G.Adj a b) (hb : (turnsOf w b).Nonempty) :
      maxDefect w 1 a b ≤ 0 := by
    rw [exact_defect w a b hab.ne hb 1, bound_lastTurns_one w b hb, sum_singleton]
    have h := harc a b hab hb
    omega
  obtain ⟨hbudget, hstep⟩ := pair_budget w i j hij.ne hi hj 1 (hdef hij hj) (hdef hij.symm hi)
  rw [bound_lastTurns_one w i hi, bound_lastTurns_one w j hj, sum_singleton, sum_singleton,
    Nat.cast_add] at hbudget
  have hlast_cost (a : Fin n) (ha : 0 < N a) (hx : (turnsOf w a).Nonempty) :
      cval w ((turnsOf w a).max' hx) ≤ L := by
    obtain ⟨t, ht⟩ := card_pos.mp ha
    obtain ⟨hta, hts⟩ := mem_filter.mp ht
    have hle : t.val ≤ ((turnsOf w a).max' hx).val := le_max' _ _ hta
    unfold cval
    omega
  have hci := hlast_cost i (by omega) hi
  let A := bound_outside w i j
  let E := A.filter (fun t => t.val < s)
  let gain (g : Fin w.length) := liftGain w 1 i j g + liftGain w 1 j i g
  change (∑ g ∈ A, gain g) ≤ _ at hbudget
  have hlength : w.length ≤ 6 * E.card + 6 * L + 5 := by
    have h := many_outside_turns G w hK2 harc hij
    change w.length ≤ 6 * A.card + 5 at h
    have hsplit := bound_cut_partition A s
    change E.card + bound_suffixCard A s = A.card at hsplit
    have htail : bound_suffixCard A s ≤ L := by
      rw [← hLs, ← bound_suffix_univ hs]
      apply card_le_card
      intro t ht
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ht).2⟩
    omega
  have hcharge (k : ℤ) (hk : ∀ g ∈ E, k ≤ gain g) :
      (E.card : ℤ) * k ≤ ∑ g ∈ A, gain g := calc
    _ = ∑ _ ∈ E, k := by simp
    _ ≤ ∑ g ∈ E, gain g := sum_le_sum hk
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun g _ _ => add_nonneg (bound_lift_nonneg w i j g) (bound_lift_nonneg w j i g))
  by_cases hjCount : 2 ≤ N j
  · have hcj := hlast_cost j (by omega) hj
    have hunit (g : Fin w.length) (hg : g ∈ E) : 1 ≤ gain g := by
      obtain ⟨hgA, hgs⟩ := mem_filter.mp hg
      obtain ⟨hgi, hgj⟩ := mem_filter.mp hgA |>.2
      let Y := univ.filter (fun t : Fin w.length => g < t ∧ (w.get t = i ∨ w.get t = j))
      have hy_mem {a : Fin n} (ha : a = i ∨ a = j) {t : Fin w.length}
          (ht : t ∈ (turnsOf w a).filter (fun t => s ≤ t.val)) : t ∈ Y := by
        obtain ⟨ht', hts⟩ := mem_filter.mp ht
        have hta : w.get t = a := (mem_filter.mp ht').2
        exact mem_filter.mpr ⟨mem_univ _, hgs.trans_le hts, hta ▸ ha⟩
      have hy : Y.Nonempty := by
        obtain ⟨t, ht⟩ := card_pos.mp (show 0 < N i by omega)
        exact ⟨t, hy_mem (Or.inl (Eq.refl i)) ht⟩
      let y := Y.min' hy
      obtain ⟨hgy, hyij⟩ := (mem_filter.mp (min'_mem Y hy)).2
      have hmiddle (t : Fin w.length) (hgt : g < t) (hty : t < y) :
          w.get t ≠ i ∧ w.get t ≠ j := by
        apply not_or.mp
        intro ht
        exact hty.not_ge (min'_le Y t (mem_filter.mpr ⟨mem_univ _, hgt, ht⟩))
      have hkeep (a : Fin n) (ha : a = i ∨ a = j) (hcount : 1 < N a) :
          y ∉ lastTurns w 1 a := by
        intro hlast
        have hle {t : Fin w.length}
            (ht : t ∈ (turnsOf w a).filter (fun t => s ≤ t.val)) : y ≤ t :=
          min'_le Y t (hy_mem ha ht)
        have hnot_lt {t : Fin w.length}
            (ht : t ∈ (turnsOf w a).filter (fun t => s ≤ t.val)) : ¬ y < t := by
          intro hyt
          have hp : 0 < ((turnsOf w a).filter (y < ·)).card :=
            card_pos.mpr ⟨t, mem_filter.mpr ⟨(mem_filter.mp ht).1, hyt⟩⟩
          exact (Nat.not_lt_of_ge hp) (mem_filter.mp hlast).2
        obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hcount
        have eyu := le_antisymm (hle hu) (le_of_not_gt (hnot_lt hu))
        have eyv := le_antisymm (hle hv) (le_of_not_gt (hnot_lt hv))
        exact huv (eyu.symm.trans eyv)
      exact hstep g y hgi hgj hgy hyij hmiddle
        (hkeep i (Or.inl (Eq.refl i)) (by omega)) (hkeep j (Or.inr rfl) (by omega))
    have hlower := (hcharge 1 hunit).trans hbudget
    simp only [mul_one] at hlower
    omega
  · have hcj : cval w ((turnsOf w j).max' hj) ≤ w.length := Nat.sub_le _ _
    have hseven (g : Fin w.length) (hg : g ∈ E) : 7 ≤ gain g := by
      have h := cut_charge w hij.ne g s (mem_filter.mp hg).2 hs.le
      change (N i : ℤ) - N j - 2 ≤ gain g at h
      omega
    have hlower := (hcharge 7 hseven).trans hbudget
    omega

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

private def alternateSnake {n : ℕ} (i j : Fin n) (t : ℕ) : Fin n :=
  if t % 4 = 0 ∨ t % 4 = 3 then i else j

private theorem snake_full_blocks {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m k : ℕ) (hk : 4*k ≤ m) :
    (∑ t ∈ range (4*k),
      (((if alternateSnake i j t = i then (m-t : ℕ) else 0) : ℤ) -
       ((if alternateSnake i j t = j then (m-t : ℕ) else 0) : ℤ))) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4*(k+1) = 4*k+1+1+1+1 by omega]
    simp only [sum_range_succ]
    rw [ih (by omega)]
    have h0 : (4*k) % 4 = 0 := by omega
    have h1 : (4*k+1) % 4 = 1 := by omega
    have h2 : (4*k+1+1) % 4 = 2 := by omega
    have h3 : (4*k+1+1+1) % 4 = 3 := by omega
    simp [alternateSnake, h0, h1, h2, h3, hij, hij.symm]
    omega

private theorem snake_difference {n : ℕ} {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    let w := List.ofFn fun t : Fin m => alternateSnake i j t.val
    0 ≤ (F w i : ℤ) - F w j ∧ (F w i : ℤ) - F w j ≤ 1 := by
  let w := List.ofFn fun t : Fin m => alternateSnake i j t.val
  have hl : w.length = m := List.length_ofFn
  have hf (a : Fin n) : F w a = ∑ t ∈ range m, if alternateSnake i j t = a then m-t else 0 := by
    unfold F turnsOf
    rw [sum_filter]
    simp only [cval, hl]
    calc
      _ = ∑ t : Fin w.length, if alternateSnake i j t.val = a then m-t.val else 0 := by
        apply sum_congr rfl
        intro t _
        simp [w]
      _ = _ := by
        rw [Fin.sum_univ_eq_sum_range (fun t => if alternateSnake i j t = a then m-t else 0) w.length, hl]
  let step (t : ℕ) : ℤ :=
    ((if alternateSnake i j t = i then (m-t : ℕ) else 0) : ℤ) -
    ((if alternateSnake i j t = j then (m-t : ℕ) else 0) : ℤ)
  have hs : (F w i : ℤ) - F w j = ∑ t ∈ range m, step t := by
    rw [hf i, hf j, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    simp only [step, apply_ite (fun x : ℕ => (x : ℤ)), Nat.cast_zero]
  let k := m / 4
  have hz : (∑ t ∈ range (4*k), step t) = 0 := snake_full_blocks hij m k (by dsimp [k]; omega)
  have h0 : (4*k) % 4 = 0 := by omega
  have h1 : (4*k+1) % 4 = 1 := by omega
  have h2 : (4*k+1+1) % 4 = 2 := by omega
  change 0 ≤ (F w i : ℤ) - F w j ∧ (F w i : ℤ) - F w j ≤ 1
  rw [hs]
  have hcases : m = 4*k ∨ m = 4*k+1 ∨ m = 4*k+1+1 ∨ m = 4*k+1+1+1 := by
    dsimp [k]; omega
  rcases hcases with hm | hm | hm | hm <;>
    rw [congrArg (fun a => ∑ t ∈ range a, step t) hm] <;>
    (try simp only [sum_range_succ]) <;>
    rw [hz] <;>
    (try simp only [zero_add, step, alternateSnake, h0, h1, h2]) <;>
    simp [hij, hij.symm] <;> omega

private def UniversalExactFormula : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)),
    Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
      (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX)

private theorem snake_universal_prefixes {n : ℕ} (he : UniversalExactFormula)
    {G : SimpleGraph (Fin n)} {i j : Fin n} (hij : G.Adj i j)
    (hi : ∀ a, G.Adj i a → a = j) (hj : ∀ a, G.Adj j a → a = i) (m : ℕ) :
    Universal G (List.ofFn fun t : Fin m => alternateSnake i j t.val) := by
  let w := List.ofFn fun t : Fin m => alternateSnake i j t.val
  have hs (t : Fin w.length) : w.get t = i ∨ w.get t = j := by
    simp only [w, List.get_ofFn]
    unfold alternateSnake
    split <;> simp_all
  have hd := snake_difference hij.ne m
  change 0 ≤ (F w i : ℤ) - F w j ∧ (F w i : ℤ) - F w j ≤ 1 at hd
  have hl (a b : Fin n) (hs' : ∀ t : Fin w.length, w.get t = a ∨ w.get t = b) : Lam w 1 a b = 0 := by
    unfold Lam
    have hz : (univ.filter fun t : Fin w.length => w.get t ≠ a ∧ w.get t ≠ b) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      have h := (mem_filter.mp ht).2
      exact (hs' t).elim h.1 h.2
    rw [hz, sum_empty]
  have hedges (a b : Fin n) (hab : G.Adj a b) (hb : (turnsOf w b).Nonempty) :
      (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    obtain ⟨t, ht⟩ := hb
    have ht' : w.get t = b := (mem_filter.mp ht).2
    rcases hs t with hh | hh
    · have hbi := ht'.symm.trans hh
      exact Or.inr ⟨hi a (hbi ▸ hab.symm), hbi⟩
    · have hbj := ht'.symm.trans hh
      exact Or.inl ⟨hj a (hbj ▸ hab.symm), hbj⟩
  apply (he G w).mpr
  intro a b hab hb
  have hp : 1 ≤ (cval w ((turnsOf w b).max' hb) : ℤ) := by
    unfold cval
    have := ((turnsOf w b).max' hb).isLt
    omega
  rcases hedges a b hab hb with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
  · subst a; subst b
    rw [hl i j hs]
    omega
  · subst a; subst b
    rw [hl j i (fun t => (hs t).symm)]
    omega

private theorem dichotomy_of_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (he : UniversalExactFormula)
    (hb : (∀ v, ∃ u, G.Adj v u) → ¬ HasK2Component G → ∀ w : List (Fin n),
      Universal G w → w.length ≤ 432*n+83) :
    [spectrum G = Set.univ, (spectrum G).Infinite,
      ∃ f : ℕ → Fin n, ∀ m, Universal G (List.ofFn fun t : Fin m => f t),
      (∃ v, ∀ u, ¬ G.Adj v u) ∨ HasK2Component G].TFAE := by
  classical
  tfae_have 1 → 2 := by
    intro h
    rw [h]
    exact Set.infinite_univ
  tfae_have 2 → 4 := by
    intro hinf
    by_contra! h
    exact hinf ((Set.finite_le_nat (432*n+83)).subset fun m hm => by
      obtain ⟨w, hlen, hw⟩ := hm
      exact hlen ▸ hb h.1 h.2 w hw)
  tfae_have 4 → 3 := by
    rintro (⟨v,hv⟩ | ⟨i,j,hij,hi,hj⟩)
    · refine ⟨fun _ => v, fun m => (he G _).mpr ?_⟩
      intro a b hab hnon
      obtain ⟨t,ht⟩ := hnon
      have hget := (mem_filter.mp ht).2
      simp only [List.get_ofFn] at hget
      exact (hv a (hget ▸ hab.symm)).elim
    · exact ⟨alternateSnake i j, snake_universal_prefixes he hij hi hj⟩
  tfae_have 3 → 1 := by
    rintro ⟨f,hf⟩
    apply Set.eq_univ_of_forall
    intro m
    exact ⟨List.ofFn fun t : Fin m => f t, List.length_ofFn, hf m⟩
  tfae_finish

end AnholcerEtAl2026

open AnholcerEtAl2026

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) :
    [spectrum G = Set.univ, (spectrum G).Infinite,
      ∃ f : ℕ → Fin n, ∀ m, Universal G (List.ofFn fun t : Fin m => f t),
      (∃ v, ∀ u, ¬ G.Adj v u) ∨ HasK2Component G].TFAE :=
  dichotomy_of_bound G AnholcerEtAl2026.universal_iff_exact
    (fun hn hk w hw => dichotomy_bound AnholcerEtAl2026.exact_defect
      AnholcerEtAl2026.universal_iff_exact AnholcerEtAl2026.pair_budget G w hn hk hw)
