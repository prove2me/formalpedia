-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.DagCheck.ansOK_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:53:53.991242+00:00
-- url     : https://prove2.me/submissions/d4f383f2-e7de-436c-b896-be40da532d52

import Theorems.hex_c6.hex_29.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_pathOK_iff
import Theorems.hex_6c.hex_4a.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_sparse_nash_iff
import Theorems.hex_63.hex_1a.Thm_NetworkEquilibriumCLS_LinearNash_DagCheck_nash_test_iff

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.DagCheck

theorem solution (G : Network) (hG : NetworkValid G) (hD : NetworkDAG G)
    (a : SparseAnswer G) :
    ansOK (dataOf G) (List.ofFn a) = true ↔ SparseAnswerValid G a := by
  have hnP : nP (dataOf G) = G.players := by simp [nP, dataOf]
  have hent : ∀ i : Fin G.players, entries (List.ofFn a) i.val = a i := by
    intro i; simp [entries, List.getD_eq_getElem?_getD]
  have hval : ∀ i : Fin G.players,
      ((∀ x ∈ entries (List.ofFn a) i.val, pathOK (dataOf G) i.val x.1 = true ∧ 0 ≤ x.2) ∧
        ((entries (List.ofFn a) i.val).map Prod.snd).sum = 1) ↔
      ((∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1) := by
    intro i
    rw [hent]
    simp only [pathOK_iff]
  simp only [ansOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, hnP]
  unfold SparseAnswerValid
  constructor
  · intro h
    have hv : ∀ i, (∀ en ∈ a i, PathListValid G i en.1 ∧ 0 ≤ en.2) ∧ ((a i).map Prod.snd).sum = 1 := by
      intro i
      have := h i.val i.isLt
      exact (hval i).1 ⟨this.1.1, this.1.2⟩
    refine ⟨hv, (sparse_nash_iff G a hv).2 ?_⟩
    intro i
    exact (nash_test_iff G hG hD a hv i).1 (h i.val i.isLt).2
  · rintro ⟨hv, hN⟩ i hi
    have hvi := (hval ⟨i, hi⟩).2 (hv ⟨i, hi⟩)
    exact ⟨hvi, (nash_test_iff G hG hD a hv ⟨i, hi⟩).2 ((sparse_nash_iff G a hv).1 hN ⟨i, hi⟩)⟩
