-- Prove2me | solution 1 for N4Code.onepo_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:47.583935+00:00
-- url     : https://prove2.me/submissions/ee11a1ff-1e71-4eb7-8cce-e3b8ae5b6ba7

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
import Theorems.hex_74.hex_3e.Thm_N4Code_types_1356_of_totalCounts
import Theorems.hex_00.hex_11.Thm_N4Code_hammingDist_row2_row3_of_types1356
import Theorems.hex_81.hex_56.Thm_N4Code_one_bit_flip_better
import Theorems.hex_4b.hex_6b.Thm_N4Code_swapRows01Code_col1
import Theorems.hex_89.hex_6c.Thm_N4Code_count_swapRows01Code
import Theorems.hex_70.hex_8b.Thm_N4Code_one_bit_flip_1_to_5
import Theorems.hex_78.hex_4b.Thm_N4Code_totalCounts_replace_eq
import Theorems.hex_ec.hex_c2.Thm_N4Code_universalBetter_of_equal_right
import Theorems.hex_06.hex_3d.Thm_N4Code_hammingDist_row0_row3_of_types1356
import Theorems.hex_e4.hex_e8.Thm_N4Code_hammingDist_row1_row3_of_types1356
import Theorems.hex_9c.hex_84.Thm_N4Code_Columns07_of_types_1356
import Theorems.hex_3a.hex_8b.Thm_N4Code_swapRows01Code_equiv
import Theorems.hex_b1.hex_00.Thm_N4Code_hammingDist_row1_row3_swapRows01
import Theorems.hex_c1.hex_cd.Thm_N4Code_totalCounts_swapRows01Code_1356
import Theorems.hex_3e.hex_24.Thm_N4Code_isLinear_of_count1_zero_1356
import Theorems.hex_c8.hex_7c.Thm_N4Code_not_even_three_weights_imp_class1_parity
import Theorems.hex_8b.hex_48.Thm_N4Code_pos_of_odd_sum
import Theorems.hex_35.hex_24.Thm_N4Code_odd_sum_of_even_one_add
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq
import Theorems.hex_05.hex_d0.Thm_N4Code_count_replace_inc
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : totalCounts C {1,3,5,6} = n)
    (hnc1 : ¬ ClassI C) (h1pos : 0 < count C 1) :
    ∃ C₁ : Code n, UniversalBetter C₁ C ∧ totalCounts C₁ {1,3,5,6} = n ∧
      count C₁ 1 = count C 1 - 1 ∧ (count C 1 = 1 → IsLinear C₁) := by
  have htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6 := types_1356_of_totalCounts C h
  have h07 : Columns07 C := Columns07_of_types_1356 C h
  have hone : Even (hammingDist (row0 C) (row3 C)) ∨
      Even (hammingDist (row2 C) (row3 C)) ∨
      Even (hammingDist (row1 C) (row3 C)) := by
    by_contra hnot
    have hnA : ¬ Even (hammingDist (row0 C) (row3 C)) := fun hA => hnot (Or.inl hA)
    have hnB : ¬ Even (hammingDist (row2 C) (row3 C)) := fun hB => hnot (Or.inr (Or.inl hB))
    have hnC : ¬ Even (hammingDist (row1 C) (row3 C)) := fun hC => hnot (Or.inr (Or.inr hC))
    have hA' : ¬ Even (count C 1 + count C 3 + count C 5) := by
      rw [hammingDist_row0_row3_of_types1356 C htypes] at hnA
      exact hnA
    have hB' : ¬ Even (count C 1 + count C 5 + count C 6) := by
      rw [hammingDist_row2_row3_of_types1356 C htypes] at hnB
      exact hnB
    have hC' : ¬ Even (count C 1 + count C 3 + count C 6) := by
      rw [hammingDist_row1_row3_of_types1356 C htypes] at hnC
      exact hnC
    have hpar := not_even_three_weights_imp_class1_parity (count C 1) (count C 3) (count C 5) (count C 6) hA' hB' hC'
    exact hnc1 ⟨hpar.1, hpar.2, h⟩
  rcases hone with hA | hB | hC
  · -- wA even: transport via swap-and-flip, then flip type 1 -> 5
    rcases exists_col1_of_count_pos C (by omega : 1 ≤ count C 1) with ⟨t, ht1⟩
    let D : Code n := swapRows01Code C
    let C₁ : Code n := replaceColumn D t col5
    have hcolD : D t = col1 := swapRows01Code_col1 C h07 t ht1
    have hcol₁ : C₁ t = col5 := by simp [C₁, replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t → C₁ u = D u := by
      intro u hu
      simp [C₁, replaceColumn, hu]
    have hevenD : Even (hammingDist (row1 D) (row3 D)) := by
      rw [hammingDist_row1_row3_swapRows01 C]
      exact hA
    have hbetterD : UniversalBetter C₁ D := one_bit_flip_1_to_5 D C₁ t hcolD hcol₁ hsame hevenD
    have hEqDC : UniversalEqual D C := universalEqual_of_equivalent C D (swapRows01Code_equiv C)
    have hbetter : UniversalBetter C₁ C := universalBetter_of_equal_right C₁ D C hbetterD hEqDC
    have hcvD : colVal (D t) = 1 := by rw [hcolD]; decide
    have htot₁ : totalCounts C₁ {1,3,5,6} = n := by
      rw [totalCounts_replace_eq D t col5 ({1,3,5,6} : Finset ℕ) (by simp [hcvD]) (by decide)]
      exact totalCounts_swapRows01Code_1356 C h07 h
    have hcnt₁ : count C₁ 1 = count C 1 - 1 := by
      have hd1 : count D 1 = count C 1 := by
        rw [count_swapRows01Code C h07 1]
        rw [show swapVal01 1 = 1 by decide]
      rw [count_replace_dec D t col5 1 (by rw [hcolD]; decide) (by decide), hd1]
    refine ⟨C₁, hbetter, htot₁, hcnt₁, ?_⟩
    intro h1
    have hcnt₀ : count C₁ 1 = 0 := by omega
    apply isLinear_of_count1_zero_1356 C₁ htot₁ hcnt₀
    have hc5 : 0 < count C₁ 5 := by
      have hd5 : count D 5 = count C 6 := by
        rw [count_swapRows01Code C h07 5]
        rw [show swapVal01 5 = 6 by decide]
      have hstep : count C₁ 5 = count D 5 + 1 :=
        count_replace_inc D t col5 5 (by rw [hcolD]; decide) (by decide)
      rw [hstep, hd5]
      omega
    have hpar35 : Odd (count C 3 + count C 5) := by
      have hwA' : Even (count C 1 + count C 3 + count C 5) := by
        rw [hammingDist_row0_row3_of_types1356 C htypes] at hA
        exact hA
      rw [h1] at hwA'
      exact odd_sum_of_even_one_add hwA'
    have h3or5 : 0 < count C 3 ∨ 0 < count C 5 := pos_of_odd_sum hpar35
    rcases h3or5 with h3 | h5
    · left
      constructor
      · have hd3 : count D 3 = count C 3 := by
          rw [count_swapRows01Code C h07 3]
          rw [show swapVal01 3 = 3 by decide]
        have hc3 : count C₁ 3 = count D 3 :=
          count_replace_eq D t col5 3 (by rw [hcolD]; decide) (by decide)
        rw [hc3, hd3]
        exact h3
      · exact hc5
    · right; right
      constructor
      · exact hc5
      · have hd6 : count D 6 = count C 5 := by
          rw [count_swapRows01Code C h07 6]
          rw [show swapVal01 6 = 5 by decide]
        have hc6 : count C₁ 6 = count D 6 :=
          count_replace_eq D t col5 6 (by rw [hcolD]; decide) (by decide)
        rw [hc6, hd6]
        exact h5
  · -- wB even: flip type 1 -> 3
    rcases exists_col1_of_count_pos C (by omega : 1 ≤ count C 1) with ⟨t, ht1⟩
    let C₁ : Code n := replaceColumn C t col3
    have hcol₁ : C₁ t = col3 := by simp [C₁, replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t → C₁ u = C u := by
      intro u hu; simp [C₁, replaceColumn, hu]
    have hbetter : UniversalBetter C₁ C := one_bit_flip_better C C₁ t ht1 hcol₁ hsame hB
    have hcv : colVal (C t) = 1 := by rw [ht1]; decide
    have htot₁ : totalCounts C₁ {1,3,5,6} = n := by
      rw [totalCounts_replace_eq C t col3 ({1,3,5,6} : Finset ℕ) (by simp [hcv]) (by decide)]
      exact h
    have hcnt₁ : count C₁ 1 = count C 1 - 1 :=
      count_replace_dec C t col3 1 (by rw [ht1]; decide) (by decide)
    refine ⟨C₁, hbetter, htot₁, hcnt₁, ?_⟩
    intro h1
    have hcnt₀ : count C₁ 1 = 0 := by omega
    apply isLinear_of_count1_zero_1356 C₁ htot₁ hcnt₀
    have hc3 : 0 < count C₁ 3 := by
      rw [count_replace_inc C t col3 3 (by rw [ht1]; decide) (by decide)]
      omega
    have hpar56 : Odd (count C 5 + count C 6) := by
      have hwB' : Even (count C 1 + count C 5 + count C 6) := by
        rw [hammingDist_row2_row3_of_types1356 C htypes] at hB
        exact hB
      rw [h1] at hwB'
      exact odd_sum_of_even_one_add hwB'
    have h5or6 : 0 < count C 5 ∨ 0 < count C 6 := pos_of_odd_sum hpar56
    rcases h5or6 with h5 | h6
    · left
      constructor
      · exact hc3
      · rw [count_replace_eq C t col3 5 (by rw [ht1]; decide) (by decide)]
        exact h5
    · right; left
      constructor
      · exact hc3
      · rw [count_replace_eq C t col3 6 (by rw [ht1]; decide) (by decide)]
        exact h6
  · -- wC even: flip type 1 -> 5
    rcases exists_col1_of_count_pos C (by omega : 1 ≤ count C 1) with ⟨t, ht1⟩
    let C₁ : Code n := replaceColumn C t col5
    have hcol₁ : C₁ t = col5 := by simp [C₁, replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t → C₁ u = C u := by
      intro u hu; simp [C₁, replaceColumn, hu]
    have hbetter : UniversalBetter C₁ C := one_bit_flip_1_to_5 C C₁ t ht1 hcol₁ hsame hC
    have hcv : colVal (C t) = 1 := by rw [ht1]; decide
    have htot₁ : totalCounts C₁ {1,3,5,6} = n := by
      rw [totalCounts_replace_eq C t col5 ({1,3,5,6} : Finset ℕ) (by simp [hcv]) (by decide)]
      exact h
    have hcnt₁ : count C₁ 1 = count C 1 - 1 :=
      count_replace_dec C t col5 1 (by rw [ht1]; decide) (by decide)
    refine ⟨C₁, hbetter, htot₁, hcnt₁, ?_⟩
    intro h1
    have hcnt₀ : count C₁ 1 = 0 := by omega
    apply isLinear_of_count1_zero_1356 C₁ htot₁ hcnt₀
    have hc5 : 0 < count C₁ 5 := by
      rw [count_replace_inc C t col5 5 (by rw [ht1]; decide) (by decide)]
      omega
    have hpar36 : Odd (count C 3 + count C 6) := by
      have hwC' : Even (count C 1 + count C 3 + count C 6) := by
        rw [hammingDist_row1_row3_of_types1356 C htypes] at hC
        exact hC
      rw [h1] at hwC'
      exact odd_sum_of_even_one_add hwC'
    have h3or6 : 0 < count C 3 ∨ 0 < count C 6 := pos_of_odd_sum hpar36
    rcases h3or6 with h3 | h6
    · left
      constructor
      · rw [count_replace_eq C t col5 3 (by rw [ht1]; decide) (by decide)]
        exact h3
      · exact hc5
    · right; right
      constructor
      · exact hc5
      · rw [count_replace_eq C t col5 6 (by rw [ht1]; decide) (by decide)]
        exact h6
end N4Code
