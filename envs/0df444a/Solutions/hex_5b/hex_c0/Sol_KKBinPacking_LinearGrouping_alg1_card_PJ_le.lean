-- Prove2me | solution 1 for KKBinPacking.LinearGrouping.alg1_card_PJ_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:51:55.227139+00:00
-- url     : https://prove2.me/submissions/1dd6b078-2f29-4dc6-a9ed-453fa8149fab

import Definitions.hex_f4.hex_24.Def_KKBinPacking_LinearGrouping_Algorithm1
import Theorems.hex_98.hex_43.Thm_KKBinPacking_LinearGrouping_alg1_lpCost_le
import Theorems.hex_39.hex_a9.Thm_KKBinPacking_LinearGrouping_alg1k_le
import Theorems.hex_58.hex_3b.Thm_KKBinPacking_LinearGrouping_alg1_numSizes_K_le
open KKBinPacking.LinearGrouping KKBinPacking.Shared

namespace KKAuxB

theorem toChunks_go_eq {α : Type*} (k : ℕ) (xs : List α) (a : Array α) (b : Array (List α))
    (ha0 : 0 < a.size) (hak : a.size ≤ k) :
    List.toChunks.go k xs a b =
      b.toList ++ (a.toList ++ xs.take (k - a.size)) :: List.toChunks k (xs.drop (k - a.size)) := by
  induction xs generalizing a b with
  | nil => simp [List.toChunks.go, List.toChunks]
  | cons x xs ih =>
    rw [List.toChunks.go]
    split
    · rename_i hh
      have hae : a.size = k := by simpa using hh
      have h1 := ih ((Array.mkEmpty k).push x) (b.push a.toList) (by simp) (by
        simp; omega)
      rw [h1]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have h2 := ih #[x] #[] (by simp) (by simp)
      simp only [hae, Nat.sub_self, List.take_zero, List.drop_zero, List.append_nil]
      have h3 : List.toChunks (k' + 1) (x :: xs) = List.toChunks.go (k' + 1) xs #[x] #[] := by
        simp [List.toChunks]
      rw [h3, h2]
      simp
    · rename_i hh
      have hlt : a.size < k := by
        have : a.size ≠ k := by simpa using hh
        omega
      have h1 := ih (a.push x) b (by simp) (by simp; omega)
      rw [h1]
      have e1 : k - (a.push x).size = k - a.size - 1 := by simp; omega
      rw [e1]
      obtain ⟨j, hj⟩ : ∃ j, k - a.size = j + 1 := ⟨k - a.size - 1, by omega⟩
      rw [hj]
      simp

theorem toChunks_cons {α : Type*} (k : ℕ) (hk : 0 < k) (x : α) (xs : List α) :
    List.toChunks k (x :: xs) = ((x :: xs).take k) :: List.toChunks k ((x :: xs).drop k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h3 : List.toChunks (k' + 1) (x :: xs) = List.toChunks.go (k' + 1) xs #[x] #[] := by
    simp [List.toChunks]
  rw [h3, toChunks_go_eq _ _ _ _ (by simp) (by simp)]
  simp

theorem toChunks_of_ne_nil {α : Type*} (k : ℕ) (hk : 0 < k) (l : List α) (hl : l ≠ []) :
    List.toChunks k l = (l.take k) :: List.toChunks k (l.drop k) := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x xs => exact toChunks_cons k hk x xs

theorem toChunks_nil {α : Type*} (k : ℕ) : List.toChunks k ([] : List α) = [] := by
  cases k <;> simp [List.toChunks]

theorem toChunks_of_length_le {α : Type*} (k : ℕ) (hk : 0 < k) (l : List α) (hl : l.length ≤ k) :
    List.toChunks k l = if l = [] then [] else [l] := by
  by_cases h : l = []
  · subst h; simp [toChunks_nil]
  · rw [toChunks_of_ne_nil k hk l h, List.take_of_length_le hl, List.drop_of_length_le hl, toChunks_nil]
    simp [h]

/-- The first group. -/
theorem linGroup_snd_eq (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) :
    (linGroup k I).2 = (((I.sort (· ≥ ·)).take k : List ℝ) : Multiset ℝ) := by
  unfold linGroup linGroups
  by_cases h : I.sort (· ≥ ·) = []
  · rw [h]; simp [toChunks_nil]
  · rw [toChunks_of_ne_nil k hk _ h]; simp

theorem card_linGroup_snd_le (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) :
    Multiset.card (linGroup k I).2 ≤ k := by
  rw [linGroup_snd_eq k hk]
  simp

theorem linGroup_snd_le (k : ℕ) (hk : 0 < k) (I : Multiset ℝ) : (linGroup k I).2 ≤ I := by
  rw [linGroup_snd_eq k hk]
  calc (((I.sort (· ≥ ·)).take k : List ℝ) : Multiset ℝ) ≤ ((I.sort (· ≥ ·) : List ℝ) : Multiset ℝ) :=
        Multiset.coe_le.mpr (List.take_sublist _ _).subperm
    _ = I := Multiset.sort_eq _ _


theorem card_K'_le (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) :
    Multiset.card (alg1K' ε I) ≤ alg1k ε I := by
  by_cases hk : alg1k ε I = 0
  · have hJ : alg1J ε I = 0 := by
      unfold alg1k at hk
      rw [Nat.ceil_eq_zero] at hk
      have h1 : ((numPieces (alg1J ε I) : ℕ) : ℝ) ≤ 0 := by
        by_contra hc
        push Not at hc
        have : 0 < (numPieces (alg1J ε I) : ℝ) * ε ^ 2 := by positivity
        linarith
      have h2 : numPieces (alg1J ε I) = 0 := by exact_mod_cast le_antisymm h1 (Nat.cast_nonneg _)
      exact Multiset.card_eq_zero.mp h2
    have : alg1K' ε I = 0 := by
      unfold alg1K' linGroup linGroups; rw [hJ]; simp [toChunks_nil]
    rw [this]; simp
  · exact card_linGroup_snd_le _ (Nat.pos_of_ne_zero hk) _

end KKAuxB

theorem solution (ε : ℝ) (hε : 0 < ε) (I : Multiset ℝ) (hI : IsInstance I)
    (tr : Alg1Trace ε I) :
    (Multiset.card tr.PJ : ℝ) ≤ (1 + 2 * ε) * (OPT I : ℝ) + 1 / (2 * ε ^ 2) + 5 / 2 := by
  have hc : Multiset.card tr.PJ = Multiset.card tr.PK + Multiset.card (alg1K' ε I) := by
    rw [Multiset.card_eq_card_of_rel tr.PJ_reduce]; simp
  have h1 := tr.PK_card
  have h2 := alg1_lpCost_le ε hε I hI tr
  have h3 := alg1_numSizes_K_le ε hε I hI
  have h4 := alg1k_le ε hε I hI
  have h5 : (Multiset.card (alg1K' ε I) : ℝ) ≤ alg1k ε I := by
    exact_mod_cast KKAuxB.card_K'_le ε hε I
  have h6 : 1 / (2 * ε ^ 2) = (1 / ε ^ 2) / 2 := by field_simp
  rw [hc, h6]
  push_cast
  nlinarith
