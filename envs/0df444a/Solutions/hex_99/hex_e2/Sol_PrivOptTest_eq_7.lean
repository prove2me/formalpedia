-- Prove2me | solution 1 for PrivOptTest.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T07:08:41.471174+00:00
-- url     : https://prove2.me/submissions/0d6a3a93-97a1-4539-a294-1912e0c5a075

import Mathlib
import Definitions.hex_83.hex_9c.Def_PrivOptTest_IsTester
import Definitions.hex_ad.hex_ad.Def_PrivOptTest_gtInput

open PrivOptTest

theorem solution (X : Finset ℝ) (hX : 3 ≤ X.card) (n t : ℕ) (htn : t ≤ n) (i j : ℕ)
    (hi : 2 ≤ i ∧ i ≤ 2 ^ Nat.log 2 (X.card - 2) + 1)
    (hj : 2 ≤ j ∧ j ≤ 2 ^ Nat.log 2 (X.card - 2) + 1) :
    opt Hthr (gtInputA X n t i) (gtInputB X n t j) = if i < j then 0 else t := by
  classical
  have hlen : (X.sort (· ≤ ·)).length = X.card := Finset.length_sort (· ≤ ·)
  have hs : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ X.card → sortedPt X a < sortedPt X b := by
    intro a b ha hab hb
    unfold sortedPt
    rw [List.getD_eq_getElem _ _ (by omega : a - 1 < (X.sort (· ≤ ·)).length),
      List.getD_eq_getElem _ _ (by omega : b - 1 < (X.sort (· ≤ ·)).length)]
    exact (Finset.sortedLT_sort X).getElem_lt_getElem_of_lt (by omega)
  have hpow : 2 ^ Nat.log 2 (X.card - 2) ≤ X.card - 2 := Nat.pow_log_le_self 2 (by omega)
  have hib : i ≤ X.card - 1 := by omega
  have hjb : j ≤ X.card - 1 := by omega
  have hJE : ∀ θ : ℝ, jointErrors (fun x => decide (θ ≤ x)) (gtInputA X n t i) (gtInputB X n t j) =
      (Finset.univ.filter fun r : Fin n => θ ≤ gtInputA X n t i r).card +
        (Finset.univ.filter fun r : Fin n => ¬ θ ≤ gtInputB X n t j r).card := by
    intro θ
    simp only [jointErrors]
    congr 1 <;> exact congrArg _ (Finset.filter_congr (fun r _ => by simp))
  have hc : ∀ m : ℕ, m ≤ n → (Finset.univ.filter fun r : Fin n => (r : ℕ) < m).card = m := by
    intro m hm
    rw [Fin.card_filter_val_lt]
    exact min_eq_right hm
  have hmem : ∀ θ : ℝ, jointErrors (fun x => decide (θ ≤ x)) (gtInputA X n t i) (gtInputB X n t j) ∈
      (fun h => jointErrors h (gtInputA X n t i) (gtInputB X n t j)) '' Hthr :=
    fun θ => ⟨fun x => decide (θ ≤ x), ⟨θ, fun _ => rfl⟩, rfl⟩
  unfold opt
  split_ifs with hij
  · apply le_antisymm _ (Nat.zero_le _)
    refine le_trans (Nat.sInf_le (hmem (sortedPt X j))) (le_of_eq ?_)
    rw [hJE, Finset.filter_eq_empty_iff.mpr, Finset.filter_eq_empty_iff.mpr]
    · rfl
    · intro r _
      rw [not_not]
      unfold gtInputB
      split_ifs
      · exact le_rfl
      · exact (hs j X.card (by omega) (by omega) le_rfl).le
    · intro r _
      rw [not_le]
      unfold gtInputA
      split_ifs
      · exact hs 1 j le_rfl (by omega) (by omega)
      · exact hs i j (by omega) hij (by omega)
  · apply le_antisymm
    · refine le_trans (Nat.sInf_le (hmem (sortedPt X X.card))) (le_of_eq ?_)
      rw [hJE, Finset.filter_eq_empty_iff.mpr, Finset.card_empty, zero_add]
      · refine (congrArg Finset.card (Finset.filter_congr ?_)).trans (hc t htn)
        intro r _
        unfold gtInputB
        by_cases h : (r : ℕ) < t
        · rw [if_pos h, not_le]
          exact ⟨fun _ => h, fun _ => hs j X.card (by omega) (by omega) le_rfl⟩
        · rw [if_neg h]
          exact ⟨fun h' => absurd le_rfl h', fun h' => absurd h' h⟩
      · intro r _
        rw [not_le]
        unfold gtInputA
        split_ifs
        · exact hs 1 X.card le_rfl (by omega) le_rfl
        · exact hs i X.card (by omega) (by omega) le_rfl
    · apply le_csInf ⟨_, hmem 0⟩
      rintro _ ⟨h, ⟨θ, hθ⟩, rfl⟩
      obtain rfl : h = fun x => decide (θ ≤ x) := funext hθ
      beta_reduce
      rw [hJE]
      have hji : sortedPt X j ≤ sortedPt X i := by
        rcases Nat.lt_or_ge j i with h1 | h1
        · exact (hs j i (by omega) h1 (by omega)).le
        · have : i = j := by omega
          rw [this]
      by_cases hθi : θ ≤ sortedPt X i
      · have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
          (fun r : Fin n => (r : ℕ) < n - t)
        rw [hc (n - t) (by omega), Finset.card_univ, Fintype.card_fin] at h1
        have h2 : (Finset.univ.filter fun r : Fin n => ¬ (r : ℕ) < n - t).card ≤
            (Finset.univ.filter fun r : Fin n => θ ≤ gtInputA X n t i r).card := by
          apply Finset.card_le_card
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨hr.1, ?_⟩
          unfold gtInputA
          rw [if_neg hr.2]
          exact hθi
        omega
      · have h2 : (Finset.univ.filter fun r : Fin n => (r : ℕ) < t).card ≤
            (Finset.univ.filter fun r : Fin n => ¬ θ ≤ gtInputB X n t j r).card := by
          apply Finset.card_le_card
          intro r hr
          rw [Finset.mem_filter] at hr ⊢
          refine ⟨hr.1, ?_⟩
          unfold gtInputB
          rw [if_pos hr.2, not_le]
          exact lt_of_le_of_lt hji (not_le.mp hθi)
        rw [hc t htn] at h2
        omega
