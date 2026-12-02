-- Prove2me | solution 1 for AnholcerEtAl2026.balanced_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:35:58.0273+00:00
-- url     : https://prove2.me/submissions/81961d27-31cd-4d80-82a9-2091ae6ac02c

import Theorems.hex_d3.hex_35.Thm_AnholcerEtAl2026_pair_budget
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Mathlib.Algebra.BigOperators.Intervals

namespace AnholcerEtAl2026
open Finset

private theorem balanced_card_turns {α : Type*} (w : List α) (p : α → Prop)
    [DecidablePred p] :
    (univ.filter fun t : Fin w.length => p (w.get t)).card =
      w.countP (fun x => decide (p x)) := by
  have h := (List.nodup_finRange w.length).card_eq_countP (P := fun t => p (w.get t))
  rw [List.toFinset_finRange] at h
  have hm : (List.finRange w.length).map w.get = w := by
    simp [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  calc
    _ = (List.finRange w.length).countP (fun t => decide (p (w.get t))) := h
    _ = ((List.finRange w.length).map w.get).countP (fun x => decide (p x)) := by
      simp only [List.countP_map, Function.comp_def]
    _ = _ := congrArg (List.countP _) hm

private theorem balanced_count_agents {n : ℕ} (w : List (Fin n)) (a : ℕ)
    (hw : ∀ x, w.count x = a) (S : Finset (Fin n)) :
    w.countP (fun x => decide (x ∈ S)) = S.card * a := by
  rw [← balanced_card_turns, ← sum_card_fiberwise_eq_card_filter univ S w.get]
  apply sum_const_nat
  intro x _
  rw [balanced_card_turns w (· = x), ← hw x, List.count_eq_countP]
  apply List.countP_congr
  simp

private theorem balanced_count_other {n : ℕ} (w : List (Fin n)) (a : ℕ)
    (hw : ∀ x, w.count x = a) (i j : Fin n) (hij : i ≠ j) :
    w.countP (fun x => decide (x ≠ i ∧ x ≠ j)) = (n - 2) * a := by
  let S := ((univ : Finset (Fin n)).erase i).erase j
  have hS : S.card = n - 2 := by
    rw [show S = (univ.erase i).erase j from rfl,
      card_erase_of_mem (by simpa using hij.symm), card_erase_of_mem (mem_univ i)]
    simp [Nat.sub_sub]
  have hp (x : Fin n) : x ∈ S ↔ x ≠ i ∧ x ≠ j := by
    simp [S, and_comm]
  simpa only [hp, hS] using balanced_count_agents w a hw S

private theorem balanced_defect_nonpos {n : ℕ} (G : SimpleGraph (Fin n))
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

private theorem balanced_append_turn {α : Type*} (u v : List α) (x : α) (hx : x ∈ v) :
    ∃ t : Fin (u ++ v).length, u.length ≤ t.val ∧ (u ++ v).get t = x := by
  obtain ⟨k, hk, hx⟩ := List.mem_iff_getElem.mp hx
  refine ⟨⟨k + u.length, by simp only [List.length_append]; omega⟩, Nat.le_add_left _ _, ?_⟩
  exact (List.getElem_append_right' u hk).symm.trans hx

private theorem balanced_blocks_of_budget
    (pair_budget : ∀ {n : ℕ} (w : List (Fin n)) (i j : Fin n) (_hij : i ≠ j)
      (_hXi : (turnsOf w i).Nonempty) (_hXj : (turnsOf w j).Nonempty) (h : ℕ)
      (_hd1 : maxDefect w h i j ≤ 0) (_hd2 : maxDefect w h j i ≤ 0),
      (∑ g ∈ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j),
          (liftGain w h i j g + liftGain w h j i g) ≤
        ((∑ t ∈ lastTurns w h i, cval w t + ∑ t ∈ lastTurns w h j, cval w t : ℕ) : ℤ)) ∧
      ∀ g y : Fin w.length, w.get g ≠ i → w.get g ≠ j → g < y → (w.get y = i ∨ w.get y = j) →
        (∀ s, g < s → s < y → w.get s ≠ i ∧ w.get s ≠ j) →
        y ∉ lastTurns w h i → y ∉ lastTurns w h j →
        1 ≤ liftGain w h i j g + liftGain w h j i g)
    (universal_iff_exact : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (w : List (Fin n)),
      Universal G w ↔ ∀ i j, G.Adj i j → ∀ hX : (turnsOf w j).Nonempty,
        (F w j : ℤ) - F w i + Lam w 1 i j ≤ cval w ((turnsOf w j).max' hX))
    {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (i j : Fin n)
    (hij : G.Adj i j) (W0 : List (Fin n)) (T : ℕ) (hT : 2 ≤ T) (B : ℕ → List (Fin n))
    (a : ℕ → ℕ) (hB : ∀ t ∈ Icc 1 T, ∀ x, (B t).count x = a t) (ha : ∀ t ∈ Icc 1 T, 1 ≤ a t)
    (hsum : 2 * n * a T ≤ (n - 2) * ∑ t ∈ Icc 1 (T - 2), a t) :
    ¬ Universal G (W0 ++ ((List.range T).map fun t => B (t + 1)).flatten) := by
  classical
  let C (k : ℕ) := ((List.range k).map fun t => B (t + 1)).flatten
  have hC (k : ℕ) : C (k + 1) = C k ++ B (k + 1) := by
    simp [C, List.range_succ]
  let P := W0 ++ C (T - 2)
  let Q := B (T - 1)
  let R := B T
  let w := (P ++ Q) ++ R
  have hw : W0 ++ C T = w := by
    have h₁ : T = (T - 1) + 1 := by omega
    have h₂ : T - 1 = (T - 2) + 1 := by omega
    have hs₁ : C T = C (T - 1) ++ B T := by
      simpa only [← h₁] using hC (T - 1)
    have hs₂ : C (T - 1) = C (T - 2) ++ B (T - 1) := by
      simpa only [← h₂] using hC (T - 2)
    simp [w, P, Q, R, hs₁, hs₂, List.append_assoc]
  change ¬ Universal G (W0 ++ C T)
  rw [hw]
  intro hu
  let p (x : Fin n) := x ≠ i ∧ x ≠ j
  have hcount (k : ℕ) (hk : k ≤ T) :
      (C k).countP (fun x => decide (p x)) = (n - 2) * ∑ t ∈ Icc 1 k, a t := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
        rw [hC, List.countP_append, ih (Nat.le_of_succ_le hk),
          sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)), Nat.mul_add]
        exact congrArg (_ + ·) (balanced_count_other _ _ (hB (k + 1)
          (mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩)) i j hij.ne)
  have hlast : T ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hpenult : T - 1 ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩
  have hmem {k : ℕ} (hk : k ∈ Icc 1 T) (x : Fin n) : x ∈ B k :=
    List.count_pos_iff.mp (by rw [hB k hk x]; exact ha k hk)
  have hR : R.length = n * a T := by
    simpa [R] using balanced_count_agents (B T) (a T) (hB T hlast) univ
  let cut := (P ++ Q).length
  have hwlen : w.length = cut + R.length := List.length_append
  have htail (x : Fin n) : ∃ t : Fin w.length, cut ≤ t.val ∧ t ∈ turnsOf w x := by
    obtain ⟨t, ht, hx⟩ := balanced_append_turn (P ++ Q) R x (hmem hlast x)
    exact ⟨t, ht, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  have hX (x : Fin n) : (turnsOf w x).Nonempty := by
    obtain ⟨t, _, ht⟩ := htail x
    exact ⟨t, ht⟩
  let d (x : Fin n) := (turnsOf w x).max' (hX x)
  have hd (x : Fin n) : cut ≤ (d x).val := by
    obtain ⟨t, hcut, ht⟩ := htail x
    exact hcut.trans (le_max' _ _ ht)
  have hgetd (x : Fin n) : w.get (d x) = x := (mem_filter.mp (max'_mem _ (hX x))).2
  have hne : (d i).val ≠ (d j).val := fun h =>
    hij.ne ((hgetd i).symm.trans ((congrArg w.get (Fin.ext h)).trans (hgetd j)))
  have hbudget : Lam w 1 i j + Lam w 1 j i < (2 * n * a T : ℕ) := by
    have hArc := (universal_iff_exact G w).mp hu
    have hi : (F w j : ℤ) - F w i + Lam w 1 i j ≤ (cval w (d j) : ℤ) :=
      hArc i j hij (hX j)
    have hj : (F w i : ℤ) - F w j + Lam w 1 j i ≤ (cval w (d i) : ℤ) :=
      hArc j i hij.symm (hX i)
    have hdi := hd i
    have hdj := hd j
    have hlength : 2 * n * a T = 2 * R.length := by rw [hR, Nat.mul_assoc]
    rw [hlength]
    unfold cval at hi hj
    omega
  have hstep := (pair_budget w i j hij.ne (hX i) (hX j) 1
    (balanced_defect_nonpos G w hu hij (hX j))
    (balanced_defect_nonpos G w hu hij.symm (hX i))).2
  obtain ⟨q, hqP, hqi⟩ := balanced_append_turn P Q i (hmem hpenult i)
  have hcutw : cut < w.length := by
    have hRpos : 0 < R.length := by
      rw [hR]
      exact Nat.mul_pos (by omega) (ha T hlast)
    omega
  let q' : Fin w.length := ⟨q.val, q.isLt.trans hcutw⟩
  have hq' : w.get q' = i := (List.getElem_append_left q.isLt).trans hqi
  have hPcut : P.length ≤ cut := by simp [cut]
  let ins : Fin P.length ↪ Fin w.length :=
    ⟨fun t => ⟨t.val, t.isLt.trans_le (hPcut.trans hcutw.le)⟩,
      fun s t h => Fin.ext (congrArg (Fin.val : Fin w.length → ℕ) h)⟩
  have hins (t : Fin P.length) : w.get (ins t) = P.get t :=
    (List.getElem_append_left (t.isLt.trans_le hPcut)).trans
      (List.getElem_append_left t.isLt)
  let E := (univ.filter fun t : Fin P.length => p (P.get t)).map ins
  let A := univ.filter fun t : Fin w.length => p (w.get t)
  let gain (t : Fin w.length) := liftGain w 1 i j t + liftGain w 1 j i t
  have hE (g : Fin w.length) (hg : g ∈ E) : p (w.get g) ∧ g.val < P.length := by
    obtain ⟨t, ht, rfl⟩ := mem_map.mp hg
    exact ⟨hins t ▸ (mem_filter.mp ht).2, t.isLt⟩
  have hgain (g : Fin w.length) (hg : g ∈ E) : 1 ≤ gain g := by
    obtain ⟨hgij, hgP⟩ := hE g hg
    let Y := univ.filter fun t : Fin w.length => g < t ∧ (w.get t = i ∨ w.get t = j)
    have hqY : q' ∈ Y := mem_filter.mpr ⟨mem_univ _, hgP.trans_le hqP, Or.inl hq'⟩
    let y := Y.min' ⟨q', hqY⟩
    obtain ⟨hgy, hyij⟩ := (mem_filter.mp (min'_mem Y ⟨q', hqY⟩)).2
    have hyle : y.val ≤ q.val := min'_le Y q' hqY
    have hycut : y.val < cut := hyle.trans_lt q.isLt
    have hmiddle (s : Fin w.length) (hgs : g < s) (hsy : s < y) : p (w.get s) := by
      have hno : ¬ (w.get s = i ∨ w.get s = j) := fun hs =>
        hsy.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ _, hgs, hs⟩))
      exact not_or.mp hno
    have hkeep (x : Fin n) : y ∉ lastTurns w 1 x := by
      intro hy
      obtain ⟨t, hcut, ht⟩ := htail x
      have hpos : 0 < ((turnsOf w x).filter (y < ·)).card :=
        card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hycut.trans_le hcut⟩⟩
      exact (Nat.not_lt_of_ge hpos) (mem_filter.mp hy).2
    exact hstep g y hgij.1 hgij.2 hgy hyij hmiddle (hkeep i) (hkeep j)
  have hnonneg (x y : Fin n) (g : Fin w.length) : 0 ≤ liftGain w 1 x y g := by
    rw [liftGain, sub_nonneg]
    exact le_sup' (f := walk w 1 x y) (mem_Icc.mpr ⟨le_rfl, g.isLt⟩)
  have hEcard : (n - 2) * (∑ t ∈ Icc 1 (T - 2), a t) ≤ E.card := by
    rw [show E.card = (univ.filter fun t : Fin P.length => p (P.get t)).card from card_map _,
      balanced_card_turns P p, show P = W0 ++ C (T - 2) from rfl, List.countP_append,
      hcount _ (Nat.sub_le _ _)]
    exact Nat.le_add_left _ _
  have hgain_sum : (∑ g ∈ A, gain g) = Lam w 1 i j + Lam w 1 j i := by
    rw [show (fun g => gain g) = fun g => liftGain w 1 i j g + liftGain w 1 j i g from rfl,
      sum_add_distrib]
    simp only [A, p, Lam, and_comm]
  have hlower : (↑E.card : ℤ) ≤ Lam w 1 i j + Lam w 1 j i := calc
    (↑E.card : ℤ) = ∑ _ ∈ E, (1 : ℤ) := by simp
    _ ≤ ∑ g ∈ E, gain g := sum_le_sum hgain
    _ ≤ ∑ g ∈ A, gain g := sum_le_sum_of_subset_of_nonneg
      (fun g hg => mem_filter.mpr ⟨mem_univ _, (hE g hg).1⟩)
      (fun g _ _ => add_nonneg (hnonneg i j g) (hnonneg j i g))
    _ = _ := hgain_sum
  have hfinal : (2 * n * a T : ℕ) ≤ E.card := hsum.trans hEcard
  exact (not_lt_of_ge (hlower.trans' (by exact_mod_cast hfinal))) hbudget

end AnholcerEtAl2026

namespace AnholcerEtAl2026
open Finset

theorem _root_.solution {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (i j : Fin n)
    (hij : G.Adj i j) (W0 : List (Fin n)) (T : ℕ) (hT : 2 ≤ T) (B : ℕ → List (Fin n))
    (a : ℕ → ℕ) (hB : ∀ t ∈ Icc 1 T, ∀ x, (B t).count x = a t) (ha : ∀ t ∈ Icc 1 T, 1 ≤ a t)
    (hsum : 2 * n * a T ≤ (n - 2) * ∑ t ∈ Icc 1 (T - 2), a t) :
    ¬ Universal G (W0 ++ ((List.range T).map fun t => B (t + 1)).flatten) := by
  exact balanced_blocks_of_budget pair_budget universal_iff_exact hn G i j hij W0 T hT B a hB ha hsum

end AnholcerEtAl2026
