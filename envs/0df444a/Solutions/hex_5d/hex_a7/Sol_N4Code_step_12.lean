-- Prove2me | solution 1 for N4Code.step_12
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:28.714802+00:00
-- url     : https://prove2.me/submissions/3dbe15f3-207c-4ee2-9c90-dcf909645096

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_81.hex_56.Thm_N4Code_one_bit_flip_better
import Theorems.hex_f7.hex_70.Thm_N4Code_Columns07_of_types16
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_70.hex_8b.Thm_N4Code_one_bit_flip_1_to_5
import Theorems.hex_aa.hex_16.Thm_N4Code_one_bit_flip_2_to_6
import Theorems.hex_b9.hex_66.Thm_N4Code_one_of_three_even
import Theorems.hex_78.hex_4b.Thm_N4Code_totalCounts_replace_eq
import Theorems.hex_3b.hex_b3.Thm_N4Code_sum_weights_even
import Theorems.hex_8c.hex_25.Thm_N4Code_colOfNat_colVal
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : totalCounts C {1,2,3,4,5,6} = n)
    (h1pos : 0 < count C 1) (h2pos : 0 < count C 2) :
    ∃ C' : Code n, UniversalBetter C' C ∧ totalCounts C' {1,2,3,4,5,6} = n ∧
      count C' 1 + count C' 2 + count C' 4 < count C 1 + count C 2 + count C 4 := by
  have h07 : Columns07 C := Columns07_of_types16 C h
  have hsum := sum_weights_even C h
  have hone := one_of_three_even hsum
  rcases hone with hA | hB | hC
  · -- A even: flip type 2 -> 6
    rcases exists_col_of_colVal C 2 (by omega : 1 ≤ count C 2) with ⟨t, ht2⟩
    let C' : Code n := replaceColumn C t col6
    have hcol : C t = colOfNat 2 := by
      have hc := colOfNat_colVal (C t)
      rw [ht2] at hc
      exact hc.symm
    have hcol' : C' t = col6 := by simp [C', replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t → C' u = C u := by
      intro u hu; simp [C', replaceColumn, hu]
    have hbetter : UniversalBetter C' C := one_bit_flip_2_to_6 C C' t hcol hcol' hsame hA
    have htot : totalCounts C' {1,2,3,4,5,6} = n := by
      rw [totalCounts_replace_eq C t col6 ({1,2,3,4,5,6} : Finset ℕ) (by simp [ht2]) (by decide)]
      exact h
    have hc2 : count C' 2 = count C 2 - 1 := count_replace_dec C t col6 2 ht2 (by decide)
    have hc4 : count C' 4 = count C 4 := count_replace_eq C t col6 4 (by intro h4; rw [ht2] at h4; norm_num at h4) (by decide)
    have hc1 : count C' 1 = count C 1 := count_replace_eq C t col6 1 (by intro h1; rw [ht2] at h1; norm_num at h1) (by decide)
    refine ⟨C', hbetter, htot, ?_⟩
    omega
  · -- B even: flip type 1 -> 3
    rcases exists_col_of_colVal C 1 (by omega : 1 ≤ count C 1) with ⟨t, ht1⟩
    let C' : Code n := replaceColumn C t col3
    have hcol : C t = col1 := (colVal_eq_one_iff_col1 (C t)).1 ht1
    have hcol' : C' t = col3 := by simp [C', replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t → C' u = C u := by
      intro u hu; simp [C', replaceColumn, hu]
    have hbetter : UniversalBetter C' C := one_bit_flip_better C C' t hcol hcol' hsame hB
    have htot : totalCounts C' {1,2,3,4,5,6} = n := by
      rw [totalCounts_replace_eq C t col3 ({1,2,3,4,5,6} : Finset ℕ) (by simp [ht1]) (by decide)]
      exact h
    have hc1 : count C' 1 = count C 1 - 1 := count_replace_dec C t col3 1 ht1 (by decide)
    have hc2 : count C' 2 = count C 2 := count_replace_eq C t col3 2 (by intro h2; rw [ht1] at h2; norm_num at h2) (by decide)
    have hc4 : count C' 4 = count C 4 := count_replace_eq C t col3 4 (by intro h4; rw [ht1] at h4; norm_num at h4) (by decide)
    refine ⟨C', hbetter, htot, ?_⟩
    omega
  · -- C even: flip type 1 -> 5
    rcases exists_col_of_colVal C 1 (by omega : 1 ≤ count C 1) with ⟨t, ht1⟩
    let C' : Code n := replaceColumn C t col5
    have hcol : C t = col1 := (colVal_eq_one_iff_col1 (C t)).1 ht1
    have hcol' : C' t = col5 := by simp [C', replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t → C' u = C u := by
      intro u hu; simp [C', replaceColumn, hu]
    have hbetter : UniversalBetter C' C := one_bit_flip_1_to_5 C C' t hcol hcol' hsame hC
    have htot : totalCounts C' {1,2,3,4,5,6} = n := by
      rw [totalCounts_replace_eq C t col5 ({1,2,3,4,5,6} : Finset ℕ) (by simp [ht1]) (by decide)]
      exact h
    have hc1 : count C' 1 = count C 1 - 1 := count_replace_dec C t col5 1 ht1 (by decide)
    have hc2 : count C' 2 = count C 2 := count_replace_eq C t col5 2 (by intro h2; rw [ht1] at h2; norm_num at h2) (by decide)
    have hc4 : count C' 4 = count C 4 := count_replace_eq C t col5 4 (by intro h4; rw [ht1] at h4; norm_num at h4) (by decide)
    refine ⟨C', hbetter, htot, ?_⟩
    omega
end N4Code
