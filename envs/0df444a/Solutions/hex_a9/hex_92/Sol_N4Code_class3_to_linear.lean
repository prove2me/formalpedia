-- Prove2me | solution 1 for N4Code.class3_to_linear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:12:45.281569+00:00
-- url     : https://prove2.me/submissions/56853cf8-b86a-4375-950e-049fc39e80ba

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_98.hex_36.Thm_N4Code_count_replace_1_3_one
import Theorems.hex_f9.hex_33.Thm_N4Code_count_replace_1_3_three
import Theorems.hex_37.hex_90.Thm_N4Code_count_replace_1_3_other
import Theorems.hex_47.hex_c8.Thm_N4Code_count_ge_two_of_two
import Theorems.hex_2f.hex_69.Thm_N4Code_exists_col7_of_count_pos
import Theorems.hex_6d.hex_5f.Thm_N4Code_Columns07_of_types_13567
import Theorems.hex_a1.hex_7e.Thm_N4Code_count_two_four_zero_of_13567
import Theorems.hex_ff.hex_cc.Thm_N4Code_Y5_empty_of_even_w23
import Theorems.hex_30.hex_a8.Thm_N4Code_hammingDist_row2_row3_eq
import Theorems.hex_9a.hex_38.Thm_N4Code_Y3_empty_of_cond2
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq
import Theorems.hex_05.hex_d0.Thm_N4Code_count_replace_inc
import Theorems.hex_13.hex_c5.Thm_N4Code_cumulative_no_y5
import Theorems.hex_3b.hex_d3.Thm_N4Code_two_bit_flip


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : ClassIII C) :
    ∃ C' : Code n, IsLinear C' ∧ UniversalEqual C' C ∧ count C' 1 = count C 1 - 1 := by
  rcases h with ⟨htot, hpar⟩
  rcases hpar with hIIIA | hIIIB
  · rcases hIIIA with ⟨h1eq, h7eq, h6eq, h3e, h5o⟩
    have h1ge : 1 ≤ count C 1 := by rw [h1eq]
    rcases exists_col1_of_count_pos C h1ge with ⟨t1, ht1⟩
    have h7ge : 1 ≤ count C 7 := by rw [h7eq]
    rcases exists_col7_of_count_pos C h7ge with ⟨t2, ht7⟩
    have htne : t1 ≠ t2 := by
      intro h
      have hv1 : colVal (C t1) = 1 := by rw [ht1]; decide
      have hv7 : colVal (C t2) = 7 := by rw [ht7]; decide
      rw [h] at hv1
      omega
    let C1 : Code n := replaceColumn C t1 col3
    let C' : Code n := replaceColumn C1 t2 col5
    have h3' : C' t1 = col3 := by
      simp [C', C1, replaceColumn, htne]
    have h5' : C' t2 = col5 := by
      simp [C', C1, replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t1 → u ≠ t2 → C' u = C u := by
      intro u hu1 hu2
      simp [C', C1, replaceColumn, hu1, hu2]
    have h07 : Columns07 C := Columns07_of_types_13567 C htot
    have h24 : count C 2 = 0 ∧ count C 4 = 0 := count_two_four_zero_of_13567 C htot
    have hflip := two_bit_flip C C' t1 t2 htne ht1 ht7 h3' h5' hsame h07
    have heq : UniversalEqual C' C :=
      (hflip.2.1).mpr ⟨h1eq, h7eq, h24.1, h24.2, h6eq, Or.inr h5o⟩
    have hlin : IsLinear C' := by
      constructor
      · intro t
        by_cases ht1' : t = t1
        · subst t
          simp [C', C1, replaceColumn, htne]
          have hv3 : colVal col3 = 3 := by decide
          rw [hv3]
          norm_num
        · by_cases ht2' : t = t2
          · subst t
            simp [C', C1, replaceColumn]
            have hv5 : colVal col5 = 5 := by decide
            rw [hv5]
            norm_num
          · have hcv : colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨
                colVal (C t) = 6 ∨ colVal (C t) = 7 := by
              have hm := colVal_mem_of_totalCounts C ({1, 3, 5, 6, 7} : Finset ℕ) htot t
              simp [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h1 | h3 | h5 | h6 | h7
              · exact Or.inl h1
              · exact Or.inr (Or.inl h3)
              · exact Or.inr (Or.inr (Or.inl h5))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h7)))
            rcases hcv with h1 | h3 | h5 | h6 | h7
            · exfalso
              have hge2 : 2 ≤ count C 1 :=
                count_ge_two_of_two C 1 t1 t (Ne.symm ht1') (by rw [ht1]; decide) h1
              omega
            · simp [C', C1, replaceColumn, ht1', ht2']
              rw [h3]
              norm_num
            · simp [C', C1, replaceColumn, ht1', ht2']
              rw [h5]
              norm_num
            · simp [C', C1, replaceColumn, ht1', ht2']
              rw [h6]
              norm_num
            · exfalso
              have hge2 : 2 ≤ count C 7 :=
                count_ge_two_of_two C 7 t2 t (Ne.symm ht2') (by rw [ht7]; decide) h7
              omega
      · have hc3 : 0 < count C' 3 := by
          have hstep1 : count C' 3 = count C1 3 :=
            count_replace_eq C1 t2 col5 3
              (by
                intro h
                have hc : colVal (C1 t2) = 7 := by
                  have hC1 : C1 t2 = C t2 := by simp [C1, replaceColumn, htne.symm]
                  rw [hC1, ht7]
                  decide
                rw [hc] at h
                norm_num at h)
              (by decide)
          rw [hstep1]
          have hstep2 : count C1 3 = count C 3 + 1 :=
            count_replace_inc C t1 col3 3 (by rw [ht1]; decide) (by decide)
          rw [hstep2]
          omega
        have hc5 : 0 < count C' 5 := by
          have hstep1 : count C' 5 = count C1 5 + 1 :=
            count_replace_inc C1 t2 col5 5
              (by
                intro h
                have hc : colVal (C1 t2) = 7 := by
                  have hC1 : C1 t2 = C t2 := by simp [C1, replaceColumn, htne.symm]
                  rw [hC1, ht7]
                  decide
                rw [hc] at h
                norm_num at h)
              (by decide)
          rw [hstep1]
          have hstep2 : count C1 5 = count C 5 :=
            count_replace_eq C t1 col3 5 (by rw [ht1]; decide) (by decide)
          rw [hstep2]
          omega
        exact Or.inl ⟨hc3, hc5⟩
    have hcnt : count C' 1 = count C 1 - 1 := by
      have h1a : count C1 1 = count C 1 - 1 :=
        count_replace_dec C t1 col3 1 (by rw [ht1]; decide) (by decide)
      have h1b : count C' 1 = count C1 1 := by
        apply count_replace_eq C1 t2 col5 1
        · intro h
          have hc : colVal (C1 t2) = 7 := by
            have hC1 : C1 t2 = C t2 := by simp [C1, replaceColumn, htne.symm]
            rw [hC1, ht7]
            decide
          rw [hc] at h
          norm_num at h
        · decide
      rw [h1b, h1a]
    exact ⟨C', hlin, heq, hcnt⟩
  · -- Class-III-b: replace a type-1 column by type 3; equality by condition (ii)
    -- of `thm:even` (Theorem 8) (`Y3_empty_of_cond2`).
    rcases hIIIB with ⟨h1, h5, h7, h3o, h6o⟩
    have h1ge : 1 ≤ count C 1 := by rw [h1]
    rcases exists_col1_of_count_pos C h1ge with ⟨t1, ht1⟩
    let C' : Code n := replaceColumn C t1 col3
    have hcol' : C' t1 = col3 := by simp [C', replaceColumn]
    have hsame : ∀ u : Fin n, u ≠ t1 → C' u = C u := by
      intro u hu
      simp [C', replaceColumn, hu]
    have h07 : Columns07 C := Columns07_of_types_13567 C htot
    have h24 : count C 2 = 0 ∧ count C 4 = 0 := count_two_four_zero_of_13567 C htot
    have heven : Even (hammingDist (row2 C) (row3 C)) := by
      rw [hammingDist_row2_row3_eq C h07, h1, h24.1, h5]
      rcases h6o with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    have hflip := cumulative_no_y5 C C' t1 ht1 hcol' hsame
      (Y5_empty_of_even_w23 C t1 ht1 heven)
    have heq : UniversalEqual C' C :=
      (hflip.2).mpr (Y3_empty_of_cond2 C t1 ht1 h07 h1 h24.1 h24.2 h5 h7 h3o h6o)
    have hlin : IsLinear C' := by
      constructor
      · intro t
        by_cases ht : t = t1
        · subst t
          have hv3 : colVal col3 = 3 := by decide
          simp [C', replaceColumn, hv3]
        · have hcv : colVal (C t) = 3 ∨ colVal (C t) = 6 := by
            have hm := colVal_mem_of_totalCounts C ({1, 3, 5, 6, 7} : Finset ℕ) htot t
            simp [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hv1 | hv3 | hv5 | hv6 | hv7
            · exfalso
              have hge : 2 ≤ count C 1 :=
                count_ge_two_of_two C 1 t1 t (Ne.symm ht) (by rw [ht1]; decide) hv1
              omega
            · exact Or.inl hv3
            · exfalso
              have hp := count_pos_of_colVal C t hv5
              omega
            · exact Or.inr hv6
            · exfalso
              have hp := count_pos_of_colVal C t hv7
              omega
          rcases hcv with hv3 | hv6
          · simp [C', replaceColumn, ht]
            rw [hv3]
            norm_num
          · simp [C', replaceColumn, ht]
            rw [hv6]
            norm_num
      · have hc3 : 0 < count C' 3 := by
          rw [count_replace_1_3_three C t1 ht1]
          rcases h3o with ⟨k, hk⟩
          omega
        have hc6 : 0 < count C' 6 := by
          rw [count_replace_1_3_other C t1 ht1 6 (by norm_num) (by norm_num)]
          rcases h6o with ⟨k, hk⟩
          omega
        exact Or.inr (Or.inl ⟨hc3, hc6⟩)
    have hcnt : count C' 1 = count C 1 - 1 := count_replace_1_3_one C t1 ht1
    exact ⟨C', hlin, heq, hcnt⟩
end N4Code
