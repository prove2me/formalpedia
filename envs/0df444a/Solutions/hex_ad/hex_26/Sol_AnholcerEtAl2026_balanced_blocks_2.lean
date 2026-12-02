-- Prove2me | solution 2 for AnholcerEtAl2026.balanced_blocks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T17:52:09.799193+00:00
-- url     : https://prove2.me/submissions/22b84c1f-a150-40c8-945c-c601bce83a5b

import Definitions.hex_77.hex_8f.Def_AnholcerEtAl2026_Defs
import Theorems.hex_6d.hex_ed.Thm_AnholcerEtAl2026_universal_iff_exact
import Theorems.hex_17.hex_7c.Thm_AnholcerEtAl2026_exact_defect
import Theorems.hex_d3.hex_35.Thm_AnholcerEtAl2026_pair_budget
import Mathlib

namespace AnholcerEtAl2026
open Finset

private lemma lastTurns_one_eq_singleton {n : ℕ} (w : List (Fin n)) (j : Fin n)
    (hX : (turnsOf w j).Nonempty) :
    lastTurns w 1 j = {(turnsOf w j).max' hX} := by
  ext t
  simp only [lastTurns, mem_filter, mem_singleton]
  constructor
  · rintro ⟨ht, hcard⟩
    have hemp : (turnsOf w j).filter (fun s => t < s) = ∅ := by
      rw [← card_eq_zero]; omega
    apply le_antisymm
    · exact le_max' _ _ ht
    · by_contra hlt
      push Not at hlt
      have hmem : (turnsOf w j).max' hX ∈ (turnsOf w j).filter (fun s => t < s) :=
        mem_filter.mpr ⟨max'_mem _ _, hlt⟩
      rw [hemp] at hmem
      exact notMem_empty _ hmem
  · rintro rfl
    refine ⟨max'_mem _ _, ?_⟩
    have hemp : (turnsOf w j).filter (fun s => (turnsOf w j).max' hX < s) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro s hs
      have h1 := (mem_filter.mp hs).1
      have h2 := (mem_filter.mp hs).2
      exact not_lt_of_ge (le_max' _ _ h1) h2
    rw [hemp, card_empty]; omega

private lemma liftGain_nonneg {n : ℕ} (w : List (Fin n)) (h : ℕ) (i j : Fin n)
    (t : Fin w.length) : 0 ≤ liftGain w h i j t := by
  unfold liftGain
  have hmem : (t : ℕ) + 1 ∈ Icc ((t : ℕ) + 1) w.length :=
    mem_Icc.mpr ⟨le_rfl, t.isLt⟩
  have hle := le_sup' (walk w h i j) hmem
  linarith

private lemma list_count_eq_card_fin {n : ℕ} (L : List (Fin n)) (a : Fin n) :
    L.count a = (univ.filter fun t : Fin L.length => L.get t = a).card := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, ih]
    have hcard : (univ.filter fun t : Fin (x :: xs).length => (x :: xs).get t = a).card =
        (if x = a then 1 else 0) + (univ.filter fun t : Fin xs.length => xs.get t = a).card := by
      let S := univ.filter (fun t : Fin (x :: xs).length => (x :: xs).get t = a)
      let S0 := S.filter (fun t => t = 0)
      let S1 := S.filter (fun t => t ≠ 0)
      have hpart : S.card = S0.card + S1.card := by
        rw [← card_union_of_disjoint]
        · congr 1; ext t; simp only [S0, S1, mem_union, mem_filter]
          by_cases h : t = 0 <;> simp [h]
        · rw [disjoint_left]; intro t ht0 ht1
          exact (mem_filter.mp ht1).2 (mem_filter.mp ht0).2
      rw [hpart]
      congr 1
      · by_cases hxa : x = a
        · have hS0 : S0 = {0} := by
            ext t; simp only [S0, S, mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · exact fun h => h.2
            · rintro rfl; exact ⟨by simpa using hxa, rfl⟩
          rw [hS0, card_singleton, if_pos hxa]
        · have hS0 : S0 = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro t ht
            have ⟨h1, h2⟩ := mem_filter.mp ht
            subst h2
            have := (mem_filter.mp h1).2
            exact hxa (by simpa using this)
          rw [hS0, card_empty, if_neg hxa]
      · refine card_bij (fun (t : Fin (x :: xs).length) (ht : t ∈ S1) =>
            t.pred (mem_filter.mp ht).2) ?_ ?_ ?_
        · intro t ht
          have ht1 := (mem_filter.mp (mem_filter.mp ht).1).2
          have ht0 := (mem_filter.mp ht).2
          simp only [mem_filter, mem_univ, true_and]
          have hget : (x :: xs).get t = xs.get (t.pred ht0) := by
            cases t using Fin.cases with
            | zero => exact absurd rfl ht0
            | succ k => simp
          rwa [← hget]
        · intro t₁ ht₁ t₂ ht₂ heq
          have h1 := (mem_filter.mp ht₁).2
          have h2 := (mem_filter.mp ht₂).2
          have := congrArg Fin.succ heq
          simpa [Fin.succ_pred] using this
        · intro k hk
          refine ⟨k.succ, ?_, by simp⟩
          simp only [S1, S, mem_filter, mem_univ, true_and]
          exact ⟨by simpa using (mem_filter.mp hk).2, Fin.succ_ne_zero k⟩
    rw [hcard]
    simp only [beq_iff_eq]
    by_cases hxa : x = a <;> simp [hxa, add_comm]

private lemma sum_count_eq_length {n : ℕ} (L : List (Fin n)) :
    ∑ x : Fin n, L.count x = L.length := by
  simp_rw [list_count_eq_card_fin]
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin L.length)))
    (t := (univ : Finset (Fin n))) (f := fun t : Fin L.length => L.get t)
    (fun _ _ => mem_univ _)
  simpa using h.symm

private lemma count_flatten_range {n : ℕ} (B : ℕ → List (Fin n)) (k : ℕ) (x : Fin n) :
    (((List.range k).map fun t => B (t + 1)).flatten).count x =
      ∑ t ∈ Icc 1 k, (B t).count x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.count_append, ih,
      List.map_singleton, List.flatten_singleton]
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext t; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hIcc, sum_insert hnot, add_comm]

end AnholcerEtAl2026

theorem solution {n : ℕ} (hn : 3 ≤ n) (G : SimpleGraph (Fin n)) (i j : Fin n)
    (hij : G.Adj i j) (W0 : List (Fin n)) (T : ℕ) (hT : 2 ≤ T) (B : ℕ → List (Fin n))
    (a : ℕ → ℕ) (hB : ∀ t ∈ Finset.Icc 1 T, ∀ x, (B t).count x = a t)
    (ha : ∀ t ∈ Finset.Icc 1 T, 1 ≤ a t)
    (hsum : 2 * n * a T ≤ (n - 2) * ∑ t ∈ Finset.Icc 1 (T - 2), a t) :
    ¬ AnholcerEtAl2026.Universal G (W0 ++ ((List.range T).map fun t => B (t + 1)).flatten) := by
  open AnholcerEtAl2026 Finset in
  intro huniv
  have hne : i ≠ j := G.ne_of_adj hij
  let P : List (Fin n) := ((List.range (T - 2)).map fun t => B (t + 1)).flatten
  let w : List (Fin n) := W0 ++ ((List.range T).map fun t => B (t + 1)).flatten
  have hw_eq : w = W0 ++ P ++ B (T - 1) ++ B T := by
    have hrange : List.range T = List.range (T - 2) ++ [T - 2, T - 1] := by
      have h1 : T = (T - 2) + 1 + 1 := by omega
      conv_lhs => rw [h1, List.range_succ, List.range_succ]
      have h2 : T - 2 + 1 = T - 1 := by omega
      rw [h2, List.append_assoc]
      rfl
    dsimp only [w, P]
    rw [hrange, List.map_append, List.flatten_append]
    have htail : (([T - 2, T - 1]).map fun t => B (t + 1)).flatten = B (T - 1) ++ B T := by
      have h1 : T - 2 + 1 = T - 1 := by omega
      have h2 : T - 1 + 1 = T := by omega
      simp [h1, h2]
    rw [htail]
    simp [List.append_assoc]
  have hw_len : w.length = W0.length + P.length + (B (T - 1)).length + (B T).length := by
    rw [hw_eq]; simp [List.length_append]; omega
  have hBT_len : (B T).length = n * a T := by
    rw [← sum_count_eq_length (B T)]
    have hT_mem : T ∈ Icc 1 T := mem_Icc.mpr ⟨by omega, le_rfl⟩
    simp_rw [hB T hT_mem]
    simp
  have hBT_pos_i : 0 < (B T).count i := by
    rw [hB T (mem_Icc.mpr ⟨by omega, le_rfl⟩) i]
    exact ha T (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hBT_pos_j : 0 < (B T).count j := by
    rw [hB T (mem_Icc.mpr ⟨by omega, le_rfl⟩) j]
    exact ha T (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hBT1_pos_i : 0 < (B (T - 1)).count i := by
    rw [hB (T - 1) (mem_Icc.mpr ⟨by omega, by omega⟩) i]
    exact ha (T - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  -- Helper: get element in w from positions in P, B (T-1), B T
  have hget_BT : ∀ k : Fin (B T).length,
      w.get ⟨W0.length + P.length + (B (T - 1)).length + k, by omega⟩ = (B T).get k := by
    intro k
    simp only [List.get_eq_getElem]
    simp_rw [hw_eq]
    rw [List.getElem_append_right (by simp [List.length_append]; omega)]
    congr 1; simp [List.length_append]; omega
  have hget_BT1 : ∀ k : Fin (B (T - 1)).length,
      w.get ⟨W0.length + P.length + k, by omega⟩ = (B (T - 1)).get k := by
    intro k
    simp only [List.get_eq_getElem]
    simp_rw [hw_eq]
    rw [List.getElem_append_left (by simp [List.length_append]; omega),
      List.getElem_append_right (by simp [List.length_append])]
    congr 1; simp [List.length_append]
  have hget_P : ∀ k : Fin P.length,
      w.get ⟨W0.length + k, by omega⟩ = P.get k := by
    intro k
    simp only [List.get_eq_getElem]
    simp_rw [hw_eq]
    rw [List.getElem_append_left (by simp [List.length_append]; omega),
      List.getElem_append_left (by simp [List.length_append]),
      List.getElem_append_right (by omega)]
    congr 1; omega
  -- Existence of turns of i and j in B T, and of i in B (T-1)
  have hex_i_BT : ∃ t : Fin w.length, W0.length + P.length + (B (T - 1)).length ≤ (t : ℕ) ∧ w.get t = i := by
    rw [list_count_eq_card_fin, card_pos] at hBT_pos_i
    rcases hBT_pos_i with ⟨k, hk⟩
    exact ⟨⟨W0.length + P.length + (B (T - 1)).length + k, by omega⟩, by simp,
      (hget_BT k).trans (mem_filter.mp hk).2⟩
  have hex_j_BT : ∃ t : Fin w.length, W0.length + P.length + (B (T - 1)).length ≤ (t : ℕ) ∧ w.get t = j := by
    rw [list_count_eq_card_fin, card_pos] at hBT_pos_j
    rcases hBT_pos_j with ⟨k, hk⟩
    exact ⟨⟨W0.length + P.length + (B (T - 1)).length + k, by omega⟩, by simp,
      (hget_BT k).trans (mem_filter.mp hk).2⟩
  have hex_i_BT1 : ∃ u : Fin w.length,
      W0.length + P.length ≤ (u : ℕ) ∧ (u : ℕ) < W0.length + P.length + (B (T - 1)).length ∧ w.get u = i := by
    rw [list_count_eq_card_fin, card_pos] at hBT1_pos_i
    rcases hBT1_pos_i with ⟨k, hk⟩
    exact ⟨⟨W0.length + P.length + k, by omega⟩, by simp, by simp,
      (hget_BT1 k).trans (mem_filter.mp hk).2⟩
  rcases hex_i_BT with ⟨ti, hti_ge, hti_eq⟩
  rcases hex_j_BT with ⟨tj, htj_ge, htj_eq⟩
  rcases hex_i_BT1 with ⟨u, hu_ge, hu_lt, hu_eq⟩
  have hXi : (turnsOf w i).Nonempty := ⟨ti, mem_filter.mpr ⟨mem_univ _, hti_eq⟩⟩
  have hXj : (turnsOf w j).Nonempty := ⟨tj, mem_filter.mpr ⟨mem_univ _, htj_eq⟩⟩
  let mi := (turnsOf w i).max' hXi
  let mj := (turnsOf w j).max' hXj
  have hmi_ge : W0.length + P.length + (B (T - 1)).length ≤ (mi : ℕ) :=
    le_trans hti_ge (le_max' (turnsOf w i) ti (mem_filter.mpr ⟨mem_univ _, hti_eq⟩))
  have hmj_ge : W0.length + P.length + (B (T - 1)).length ≤ (mj : ℕ) :=
    le_trans htj_ge (le_max' (turnsOf w j) tj (mem_filter.mpr ⟨mem_univ _, htj_eq⟩))
  have hmi_ne_mj : mi ≠ mj := by
    intro heq
    have h1 : w.get mi = i := (mem_filter.mp (max'_mem (turnsOf w i) hXi)).2
    have h2 : w.get mj = j := (mem_filter.mp (max'_mem (turnsOf w j) hXj)).2
    exact hne (by rw [← h1, heq, h2])
  -- Derive maxDefect ≤ 0 on both arcs from universal_iff_exact + exact_defect
  have hexact_univ := (universal_iff_exact G w).mp huniv
  have hd1 : maxDefect w 1 i j ≤ 0 := by
    rw [exact_defect w i j hne hXj 1, lastTurns_one_eq_singleton w j hXj, sum_singleton]
    have hle := hexact_univ i j hij hXj
    linarith
  have hd2 : maxDefect w 1 j i ≤ 0 := by
    rw [exact_defect w j i hne.symm hXi 1, lastTurns_one_eq_singleton w i hXi, sum_singleton]
    have hle := hexact_univ j i hij.symm hXi
    linarith
  -- Apply pair_budget
  have ⟨hbudget_upper, hbudget_lower⟩ := pair_budget w i j hne hXi hXj 1 hd1 hd2
  -- Upper bound on RHS of pair_budget: cval mi + cval mj ≤ 2 * n * a T - 1
  have hrhs_le : (∑ t ∈ lastTurns w 1 i, cval w t + ∑ t ∈ lastTurns w 1 j, cval w t : ℕ) ≤
      2 * n * a T - 1 := by
    rw [lastTurns_one_eq_singleton w i hXi, lastTurns_one_eq_singleton w j hXj,
      sum_singleton, sum_singleton]
    unfold cval
    have hmi_ne_val : (mi : ℕ) ≠ (mj : ℕ) := fun h => hmi_ne_mj (Fin.ext h)
    have h1 : w.length - (mi : ℕ) ≤ (B T).length := by omega
    have h2 : w.length - (mj : ℕ) ≤ (B T).length := by omega
    have hstrict : (w.length - (mi : ℕ)) + (w.length - (mj : ℕ)) ≤ 2 * (B T).length - 1 := by
      have haT : 1 ≤ a T := ha T (mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hBT_pos : 1 ≤ (B T).length := by rw [hBT_len]; nlinarith
      omega
    rw [hBT_len] at hstrict
    have hmul : 2 * (n * a T) = 2 * n * a T := by ring
    omega
  -- Lower bound on LHS of pair_budget via third-party turns in P
  let S_third : Finset (Fin w.length) :=
    univ.filter fun t : Fin w.length =>
      W0.length ≤ (t : ℕ) ∧ (t : ℕ) < W0.length + P.length ∧ w.get t ≠ i ∧ w.get t ≠ j
  have hS_sub : S_third ⊆ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j) := by
    intro t ht
    have h := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, h.2.2⟩
  have hS_card : S_third.card = (n - 2) * ∑ t ∈ Icc 1 (T - 2), a t := by
    let SP : Finset (Fin P.length) := univ.filter fun k : Fin P.length => P.get k ≠ i ∧ P.get k ≠ j
    have hbij : S_third.card = SP.card := by
      refine card_bij (fun (t : Fin w.length) (ht : t ∈ S_third) =>
          ⟨(t : ℕ) - W0.length, by
            have h := (mem_filter.mp ht).2; omega⟩) ?_ ?_ ?_
      · intro t ht
        have h := (mem_filter.mp ht).2
        simp only [SP, mem_filter, mem_univ, true_and]
        have hidx : t = ⟨W0.length + ((t : ℕ) - W0.length), by omega⟩ := by
          ext; simp; omega
        have hget : w.get t = P.get ⟨(t : ℕ) - W0.length, by omega⟩ := by
          conv_lhs => rw [hidx]
          exact hget_P ⟨(t : ℕ) - W0.length, by omega⟩
        rw [← hget]
        exact h.2.2
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 := (mem_filter.mp ht₁).2
        have h2 := (mem_filter.mp ht₂).2
        have hv : (t₁ : ℕ) - W0.length = (t₂ : ℕ) - W0.length := congrArg Fin.val heq
        ext; omega
      · intro k hk
        have hk' := (mem_filter.mp hk).2
        refine ⟨⟨W0.length + k, by omega⟩, ?_, by ext; simp⟩
        simp only [S_third, mem_filter, mem_univ, true_and]
        refine ⟨by omega, by omega, ?_⟩
        rw [hget_P k]
        exact hk'
    rw [hbij]
    have hfiber : SP.card = ∑ x ∈ univ.filter (fun x : Fin n => x ≠ i ∧ x ≠ j), P.count x := by
      have hf := card_eq_sum_card_fiberwise (s := SP)
        (t := univ.filter (fun x : Fin n => x ≠ i ∧ x ≠ j))
        (f := fun k : Fin P.length => P.get k)
        (fun k hk => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩)
      rw [hf]
      refine sum_congr rfl fun x hx => ?_
      rw [list_count_eq_card_fin]
      congr 1; ext k
      simp only [SP, mem_filter, mem_univ, true_and]
      have hx' := (mem_filter.mp hx).2
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨⟨by rw [h]; exact hx'.1, by rw [h]; exact hx'.2⟩, h⟩
    rw [hfiber]
    have hP_count : ∀ x : Fin n, P.count x = ∑ t ∈ Icc 1 (T - 2), a t := by
      intro x
      dsimp only [P]
      rw [count_flatten_range]
      refine sum_congr rfl fun t ht => ?_
      have htT : t ∈ Icc 1 T := mem_Icc.mpr ⟨(mem_Icc.mp ht).1, by have := (mem_Icc.mp ht).2; omega⟩
      exact hB t htT x
    simp_rw [hP_count]
    rw [sum_const, smul_eq_mul]
    congr 1
    have hfilt : (univ.filter fun x : Fin n => x ≠ i ∧ x ≠ j) = (univ.erase i).erase j := by
      ext x; simp [and_comm]
    rw [hfilt, card_erase_of_mem (mem_erase.mpr ⟨hne.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  have hge_one : ∀ g ∈ S_third, (1 : ℤ) ≤ liftGain w 1 i j g + liftGain w 1 j i g := by
    intro g hg
    have hg' := (mem_filter.mp hg).2
    let A : Finset (Fin w.length) :=
      univ.filter fun y : Fin w.length => g < y ∧ (w.get y = i ∨ w.get y = j)
    have hgu : g < u := by
      change (g : ℕ) < (u : ℕ); omega
    have hA_ne : A.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ _, hgu, Or.inl hu_eq⟩⟩
    let y := A.min' hA_ne
    have hy_mem := mem_filter.mp (min'_mem A hA_ne)
    have hy_le_u : y ≤ u := min'_le A u (mem_filter.mpr ⟨mem_univ _, hgu, Or.inl hu_eq⟩)
    have hy_not_i : y ∉ lastTurns w 1 i := by
      rw [lastTurns_one_eq_singleton w i hXi, mem_singleton]
      intro heq
      have h1 : (y : ℕ) < W0.length + P.length + (B (T - 1)).length :=
        lt_of_le_of_lt hy_le_u hu_lt
      have h2 : (mi : ℕ) = (y : ℕ) := congrArg Fin.val heq.symm
      omega
    have hy_not_j : y ∉ lastTurns w 1 j := by
      rw [lastTurns_one_eq_singleton w j hXj, mem_singleton]
      intro heq
      have h1 : (y : ℕ) < W0.length + P.length + (B (T - 1)).length :=
        lt_of_le_of_lt hy_le_u hu_lt
      have h2 : (mj : ℕ) = (y : ℕ) := congrArg Fin.val heq.symm
      omega
    have hmid : ∀ s : Fin w.length, g < s → s < y → w.get s ≠ i ∧ w.get s ≠ j := by
      intro s hgs hsy
      constructor
      · intro hsi
        have hsA : s ∈ A := mem_filter.mpr ⟨mem_univ _, hgs, Or.inl hsi⟩
        exact not_le_of_gt hsy (min'_le A s hsA)
      · intro hsj
        have hsA : s ∈ A := mem_filter.mpr ⟨mem_univ _, hgs, Or.inr hsj⟩
        exact not_le_of_gt hsy (min'_le A s hsA)
    exact hbudget_lower g y hg'.2.2.1 hg'.2.2.2 hy_mem.2.1 hy_mem.2.2 hmid hy_not_i hy_not_j
  have hsum_lower : (S_third.card : ℤ) ≤
      ∑ g ∈ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j),
        (liftGain w 1 i j g + liftGain w 1 j i g) := by
    calc (S_third.card : ℤ)
        = ∑ _g ∈ S_third, (1 : ℤ) := by simp
      _ ≤ ∑ g ∈ S_third, (liftGain w 1 i j g + liftGain w 1 j i g) :=
          sum_le_sum hge_one
      _ ≤ ∑ g ∈ univ.filter (fun t : Fin w.length => w.get t ≠ i ∧ w.get t ≠ j),
            (liftGain w 1 i j g + liftGain w 1 j i g) :=
          sum_le_sum_of_subset_of_nonneg hS_sub fun g _ _ =>
            add_nonneg (liftGain_nonneg w 1 i j g) (liftGain_nonneg w 1 j i g)
  have hfinal : (S_third.card : ℤ) ≤ ((2 * n * a T - 1 : ℕ) : ℤ) := by
    have h1 := hsum_lower.trans hbudget_upper
    have h2 : ((∑ t ∈ lastTurns w 1 i, cval w t + ∑ t ∈ lastTurns w 1 j, cval w t : ℕ) : ℤ) ≤
        ((2 * n * a T - 1 : ℕ) : ℤ) := by exact_mod_cast hrhs_le
    linarith
  have hfinal_nat : S_third.card ≤ 2 * n * a T - 1 := by exact_mod_cast hfinal
  rw [hS_card] at hfinal_nat
  have haT : 1 ≤ a T := ha T (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have h2naT : 1 ≤ 2 * n * a T := by nlinarith
  omega
