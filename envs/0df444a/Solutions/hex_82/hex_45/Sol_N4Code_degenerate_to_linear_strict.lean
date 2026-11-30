-- Prove2me | solution 1 for N4Code.degenerate_to_linear_strict
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:14.716726+00:00
-- url     : https://prove2.me/submissions/b8b7ea91-1b07-4566-99f5-5b0491e8dd0d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_68.hex_62.Thm_N4Code_rows_subset_replace_col3_col5
import Theorems.hex_ab.hex_57.Thm_N4Code_rows_subset_replace_col5_col3
import Theorems.hex_20.hex_c6.Thm_N4Code_rows_subset_replace_col6_col3
import Theorems.hex_31.hex_b5.Thm_N4Code_counts_not_two_pos_of_not_linear
import Theorems.hex_7c.hex_6b.Thm_N4Code_universalStrictBetter_of_rows_subset
import Theorems.hex_08.hex_14.Thm_N4Code_new_row_replace_col3_col5
import Theorems.hex_91.hex_20.Thm_N4Code_new_row_replace_col5_col3
import Theorems.hex_51.hex_35.Thm_N4Code_new_row_replace_col6_col3
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec
import Theorems.hex_05.hex_d0.Thm_N4Code_count_replace_inc


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (hn : 2 ≤ n) (h : totalCounts C {1,3,5,6} = n)
    (h1 : count C 1 = 0) (hnlin : ¬ IsLinear C) :
    ∃ C' : Code n, IsLinear C' ∧ UniversalStrictBetter C' C := by
  have htypes : ∀ t : Fin n, colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 := by
    intro t
    have hm := colVal_mem_of_totalCounts C ({1,3,5,6} : Finset ℕ) h t
    simp [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hv1 | hv3 | hv5 | hv6
    · exfalso; have hp : 1 ≤ count C 1 := count_pos_of_colVal C t hv1; omega
    · left; exact hv3
    · right; left; exact hv5
    · right; right; exact hv6
  have hnot2 := counts_not_two_pos_of_not_linear C htypes hnlin
  have hsum : count C 3 + count C 5 + count C 6 = n := by
    simp [totalCounts, Finset.sum_insert] at h
    omega
  by_cases h3pos : 0 < count C 3
  · have h5z : count C 5 = 0 := by
      by_contra hnot; have h5pos : 0 < count C 5 := by omega
      exact hnot2 (Or.inl ⟨h3pos, h5pos⟩)
    have h6z : count C 6 = 0 := by
      by_contra hnot; have h6pos : 0 < count C 6 := by omega
      exact hnot2 (Or.inr (Or.inl ⟨h3pos, h6pos⟩))
    have h3_eq : count C 3 = n := by omega
    have hall3 : ∀ u, C u = col3 := by
      intro u
      rcases htypes u with hv3 | hv5 | hv6
      · exact (colVal_eq_three_iff_col3 (C u)).1 hv3
      · exfalso; have hp : 1 ≤ count C 5 := count_pos_of_colVal C u hv5; omega
      · exfalso; have hp : 1 ≤ count C 6 := count_pos_of_colVal C u hv6; omega
    rcases exists_col_of_colVal C 3 (by omega : 1 ≤ count C 3) with ⟨t, ht3⟩
    let C' : Code n := replaceColumn C t col5
    have hrows := rows_subset_replace_col3_col5 C t hall3
    have hnew : ∃ j' : Fin 4, ∀ j : Fin 4, row C j ≠ row C' j' := ⟨1, new_row_replace_col3_col5 C t hn hall3⟩
    have hstrict : UniversalStrictBetter C' C := universalStrictBetter_of_rows_subset C C' hrows hnew
    have hlin : IsLinear C' := by
      constructor
      · intro u
        by_cases hu : u = t
        · subst u; simp [C', replaceColumn]; decide
        · have hc : C u = col3 := hall3 u
          simp [C', replaceColumn, hu, hc]; decide
      · have hc3 : 0 < count C' 3 := by
          rw [count_replace_dec C t col5 3 (by rw [hall3 t]; decide) (by decide)]
          rw [h3_eq]
          omega
        have hc5 : 0 < count C' 5 := by
          rw [count_replace_inc C t col5 5 (by rw [hall3 t]; decide) (by decide)]
          omega
        exact Or.inl ⟨hc3, hc5⟩
    exact ⟨C', hlin, hstrict⟩
  · by_cases h5pos : 0 < count C 5
    · have h3z : count C 3 = 0 := by omega
      have h6z : count C 6 = 0 := by
        by_contra hnot; have h6pos : 0 < count C 6 := by omega
        exact hnot2 (Or.inr (Or.inr ⟨h5pos, h6pos⟩))
      have h5_eq : count C 5 = n := by omega
      have hall5 : ∀ u, C u = col5 := by
        intro u
        rcases htypes u with hv3 | hv5 | hv6
        · exfalso; have hp : 1 ≤ count C 3 := count_pos_of_colVal C u hv3; omega
        · exact (colVal_eq_five_iff_col5 (C u)).1 hv5
        · exfalso; have hp : 1 ≤ count C 6 := count_pos_of_colVal C u hv6; omega
      rcases exists_col_of_colVal C 5 (by omega : 1 ≤ count C 5) with ⟨t, ht5⟩
      let C' : Code n := replaceColumn C t col3
      have hrows := rows_subset_replace_col5_col3 C t hall5
      have hnew : ∃ j' : Fin 4, ∀ j : Fin 4, row C j ≠ row C' j' := ⟨2, new_row_replace_col5_col3 C t hn hall5⟩
      have hstrict : UniversalStrictBetter C' C := universalStrictBetter_of_rows_subset C C' hrows hnew
      have hlin : IsLinear C' := by
        constructor
        · intro u
          by_cases hu : u = t
          · subst u; simp [C', replaceColumn]; decide
          · have hc : C u = col5 := hall5 u
            simp [C', replaceColumn, hu, hc]; decide
        · have hc5 : 0 < count C' 5 := by
            rw [count_replace_dec C t col3 5 (by rw [hall5 t]; decide) (by decide)]
            rw [h5_eq]
            omega
          have hc3 : 0 < count C' 3 := by
            rw [count_replace_inc C t col3 3 (by rw [hall5 t]; decide) (by decide)]
            omega
          exact Or.inl ⟨hc3, hc5⟩
      exact ⟨C', hlin, hstrict⟩
    · have h3z : count C 3 = 0 := by omega
      have h5z : count C 5 = 0 := by omega
      have h6pos : 0 < count C 6 := by omega
      have h6_eq : count C 6 = n := by omega
      have hall6 : ∀ u, C u = col6 := by
        intro u
        rcases htypes u with hv3 | hv5 | hv6
        · exfalso; have hp : 1 ≤ count C 3 := count_pos_of_colVal C u hv3; omega
        · exfalso; have hp : 1 ≤ count C 5 := count_pos_of_colVal C u hv5; omega
        · exact (colVal_eq_six_iff_col6 (C u)).1 hv6
      rcases exists_col_of_colVal C 6 (by omega : 1 ≤ count C 6) with ⟨t, ht6⟩
      let C' : Code n := replaceColumn C t col3
      have hrows := rows_subset_replace_col6_col3 C t hall6
      have hnew : ∃ j' : Fin 4, ∀ j : Fin 4, row C j ≠ row C' j' := ⟨3, new_row_replace_col6_col3 C t hn hall6⟩
      have hstrict : UniversalStrictBetter C' C := universalStrictBetter_of_rows_subset C C' hrows hnew
      have hlin : IsLinear C' := by
        constructor
        · intro u
          by_cases hu : u = t
          · subst u; simp [C', replaceColumn]; decide
          · have hc : C u = col6 := hall6 u
            simp [C', replaceColumn, hu, hc]; decide
        · have hc6 : 0 < count C' 6 := by
            rw [count_replace_dec C t col3 6 (by rw [hall6 t]; decide) (by decide)]
            rw [h6_eq]
            omega
          have hc3 : 0 < count C' 3 := by
            rw [count_replace_inc C t col3 3 (by rw [hall6 t]; decide) (by decide)]
            omega
          exact Or.inr (Or.inl ⟨hc3, hc6⟩)
      exact ⟨C', hlin, hstrict⟩
end N4Code
