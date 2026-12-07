-- Prove2me | solution 1 for PrivOptTest.remark_3_6_blocks
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:32:10.650888+00:00
-- url     : https://prove2.me/submissions/148c6dc9-be8c-472d-8dc1-f697eccf49b7

import Mathlib
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_d9.hex_98.Def_PrivOptTest_Trie

namespace PrivOptTest

theorem take_orderedInsert_perm (c : ℕ) :
    ∀ (K : List ℕ) (k : ℕ), 1 ≤ k →
      ∃ e, (K.orderedInsert (· ≤ ·) c |>.take k).Perm (e :: K.take (k - 1))
  | [], k, hk => ⟨c, by obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp⟩
  | h :: t, k, hk => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    by_cases hc : c ≤ h
    · exact ⟨c, by simp [List.orderedInsert, hc]⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk'
      · exact ⟨h, by simp [List.orderedInsert, hc]⟩
      · obtain ⟨e, he⟩ := take_orderedInsert_perm c t k hk'
        refine ⟨e, ?_⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk'
        simp only [List.orderedInsert, hc, if_false, List.take_succ_cons, Nat.add_sub_cancel]
        simp only [Nat.add_sub_cancel] at he
        exact (he.cons h).trans (List.Perm.swap e h _)

theorem drop_perm_getElem (l : List ℕ) (j : ℕ) (hj : j < l.length) :
    ∃ e, (l.drop j).Perm (e :: l.drop (j + 1)) :=
  ⟨l[j], by rw [List.drop_eq_getElem_cons hj]⟩

theorem drop_orderedInsert_perm (c : ℕ) :
    ∀ (K : List ℕ) (j : ℕ), j ≤ K.length →
      ∃ e, (K.orderedInsert (· ≤ ·) c |>.drop j).Perm (e :: K.drop j)
  | [], j, hj => ⟨c, by simp at hj; subst hj; simp⟩
  | h :: t, j, hj => by
    by_cases hc : c ≤ h
    · rcases j with _ | j
      · exact ⟨c, by simp [List.orderedInsert, hc]⟩
      · simp only [List.orderedInsert, hc, if_true, List.drop_succ_cons]
        exact drop_perm_getElem (h :: t) j (by simpa using hj)
    · rcases j with _ | j
      · exact ⟨c, by
          simp only [List.orderedInsert, hc, if_false, List.drop_zero]
          exact ((List.perm_orderedInsert _ c t).cons h).trans (List.Perm.swap c h t)⟩
      · simp only [List.orderedInsert, hc, if_false, List.drop_succ_cons]
        exact drop_orderedInsert_perm c t j (by simpa using hj)

theorem oneReplaced_of_perm {P P' T : List ℕ} {e e' : ℕ} (h : P.Perm (e :: T))
    (h' : P'.Perm (e' :: T)) : OneReplaced P P' :=
  ⟨e, e', ((h'.cons e).trans (List.Perm.swap e' e T)).trans (h.cons e').symm⟩

end PrivOptTest

open PrivOptTest in
theorem solution {n : ℕ} (S S' : Fin n → ℕ) (k : ℕ)
    (h : PrivLearn.Generic.Neighbors S S') :
    PrivOptTest.OneReplaced (PrivOptTest.blockUp k S) (PrivOptTest.blockUp k S') ∧
      PrivOptTest.OneReplaced (PrivOptTest.blockDown k S) (PrivOptTest.blockDown k S') := by
  obtain ⟨i, -, hi⟩ := h
  set R := (List.ofFn S).eraseIdx i with hR
  have hR' : (List.ofFn S').eraseIdx i = R := by
    apply List.ext_getElem
    · simp [hR, List.length_eraseIdx]
    · intro j h1 h2
      simp only [hR, List.getElem_eraseIdx, List.getElem_ofFn]
      split_ifs with hj
      · exact (hi _ (fun he => by rw [Fin.ext_iff] at he; simp at he; omega)).symm
      · exact (hi _ (fun he => by rw [Fin.ext_iff] at he; simp at he; omega)).symm
  have key : ∀ T : Fin n → ℕ, (List.ofFn T).eraseIdx i = R →
      sortedRecs T = (R.insertionSort (· ≤ ·)).orderedInsert (· ≤ ·) (T i) := by
    intro T hT
    have hp : (List.ofFn T).Perm (T i :: R) := by
      have := List.getElem_cons_eraseIdx_perm (l := List.ofFn T) (n := i) (by simp)
      rw [hT] at this
      simpa using this.symm
    unfold sortedRecs
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · exact List.pairwise_insertionSort _ _
    · exact List.Pairwise.orderedInsert _ _ (List.pairwise_insertionSort _ _)
    · exact ((List.perm_insertionSort _ _).trans hp).trans
        (((List.perm_insertionSort _ R).symm.cons _).trans (List.perm_orderedInsert _ _ _).symm)
  have hlen : (R.insertionSort (· ≤ ·)).length + 1 = n := by
    rw [List.length_insertionSort, hR, List.length_eraseIdx]
    have := i.isLt
    simp; omega
  set K := R.insertionSort (· ≤ ·)
  refine ⟨?_, ?_⟩
  · unfold blockUp
    rw [key S rfl, key S' hR']
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨0, 0, ?_⟩
      rw [List.drop_eq_nil_of_le (by simp [List.orderedInsert_length]; omega),
        List.drop_eq_nil_of_le (by simp [List.orderedInsert_length]; omega)]
    · obtain ⟨e, he⟩ := drop_orderedInsert_perm (S i) K (n - k) (by omega)
      obtain ⟨e', he'⟩ := drop_orderedInsert_perm (S' i) K (n - k) (by omega)
      exact oneReplaced_of_perm he he'
  · unfold blockDown
    rw [key S rfl, key S' hR']
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, 0, by simp⟩
    · obtain ⟨e, he⟩ := take_orderedInsert_perm (S i) K k hk
      obtain ⟨e', he'⟩ := take_orderedInsert_perm (S' i) K k hk
      exact oneReplaced_of_perm he he'
