-- Prove2me | solution 1 for N4Code.class2_to_class1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:47:06.586476+00:00
-- url     : https://prove2.me/submissions/681eb519-d82e-4cc2-a159-b6ab152ef997

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_5f.hex_8e.Thm_N4Code_Y3_empty_of_w03_w13_odd
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
import Theorems.hex_74.hex_3e.Thm_N4Code_types_1356_of_totalCounts
import Theorems.hex_00.hex_11.Thm_N4Code_hammingDist_row2_row3_of_types1356
import Theorems.hex_47.hex_a1.Thm_N4Code_hammingDist_row0_row2_of_types1356
import Theorems.hex_d2.hex_99.Thm_N4Code_hammingDist_row1_row2_of_types1356
import Theorems.hex_98.hex_36.Thm_N4Code_count_replace_1_3_one
import Theorems.hex_f9.hex_33.Thm_N4Code_count_replace_1_3_three
import Theorems.hex_37.hex_90.Thm_N4Code_count_replace_1_3_other
import Theorems.hex_ff.hex_cc.Thm_N4Code_Y5_empty_of_even_w23
import Theorems.hex_13.hex_c5.Thm_N4Code_cumulative_no_y5


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (h : ClassII C) :
    ∃ C' : Code n, ClassI C' ∧ UniversalEqual C' C ∧ count C' 1 = count C 1 - 1 := by
  rcases h with ⟨h1pos, htot, hpar⟩
  have h1ge : 1 ≤ count C 1 := by omega
  rcases exists_col1_of_count_pos C h1ge with ⟨t, ht1⟩
  let C' : Code n := replaceColumn C t col3
  have hcol' : C' t = col3 := by simp [C', replaceColumn]
  have hsame : ∀ u : Fin n, u ≠ t → C' u = C u := by
    intro u hu
    simp [C', replaceColumn, hu]
  have htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨
      colVal (C t) = 5 ∨ colVal (C t) = 6 := types_1356_of_totalCounts C htot
  have heven : Even (hammingDist (row2 C) (row3 C)) := by
    rw [hammingDist_row2_row3_of_types1356 C htypes]
    rcases hpar with hIIa | hIIb
    · rcases hIIa with ⟨h1e, _h3e, h5o, h6o⟩
      rcases h1e with ⟨a, ha⟩
      rcases h5o with ⟨b, hb⟩
      rcases h6o with ⟨c, hc⟩
      exact ⟨a + b + c + 1, by omega⟩
    · rcases hIIb with ⟨h1e, _h3o, h5e, h6e⟩
      rcases h1e with ⟨a, ha⟩
      rcases h5e with ⟨b, hb⟩
      rcases h6e with ⟨c, hc⟩
      exact ⟨a + b + c, by omega⟩
  have hw0 : Odd (hammingDist (row0 C) (row2 C)) := by
    rw [hammingDist_row0_row2_of_types1356 C htypes]
    rcases hpar with hIIa | hIIb
    · rcases hIIa with ⟨_h1e, h3e, _h5o, h6o⟩
      rcases h3e with ⟨a, ha⟩
      rcases h6o with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    · rcases hIIb with ⟨_h1e, h3o, _h5e, h6e⟩
      rcases h3o with ⟨a, ha⟩
      rcases h6e with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
  have hw1 : Odd (hammingDist (row1 C) (row2 C)) := by
    rw [hammingDist_row1_row2_of_types1356 C htypes]
    rcases hpar with hIIa | hIIb
    · rcases hIIa with ⟨_h1e, h3e, h5o, _h6o⟩
      rcases h3e with ⟨a, ha⟩
      rcases h5o with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    · rcases hIIb with ⟨_h1e, h3o, h5e, _h6e⟩
      rcases h3o with ⟨a, ha⟩
      rcases h5e with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
  have hflip := cumulative_no_y5 C C' t ht1 hcol' hsame
    (Y5_empty_of_even_w23 C t ht1 heven)
  have heq : UniversalEqual C' C :=
    (hflip.2).mpr (Y3_empty_of_w03_w13_odd C t ht1 hw0 hw1)
  have hc1' : ClassI C' := by
    constructor
    · have hcnt : count C' 1 = count C 1 - 1 := count_replace_1_3_one C t ht1
      rw [hcnt]
      rcases hpar with hIIa | hIIb
      · rcases hIIa with ⟨h1e, _h3e, _h5o, _h6o⟩
        rcases h1e with ⟨a, ha⟩
        exact ⟨a - 1, by omega⟩
      · rcases hIIb with ⟨h1e, _h3o, _h5e, _h6e⟩
        rcases h1e with ⟨a, ha⟩
        exact ⟨a - 1, by omega⟩
    · constructor
      · rcases hpar with hIIa | hIIb
        · rcases hIIa with ⟨_h1e, h3e, h5o, h6o⟩
          right
          constructor
          · rw [count_replace_1_3_three C t ht1]
            rcases h3e with ⟨a, ha⟩
            exact ⟨a, by omega⟩
          · constructor
            · rw [count_replace_1_3_other C t ht1 5 (by norm_num) (by norm_num)]
              exact h5o
            · rw [count_replace_1_3_other C t ht1 6 (by norm_num) (by norm_num)]
              exact h6o
        · rcases hIIb with ⟨_h1e, h3o, h5e, h6e⟩
          left
          constructor
          · rw [count_replace_1_3_three C t ht1]
            rcases h3o with ⟨a, ha⟩
            exact ⟨a + 1, by omega⟩
          · constructor
            · rw [count_replace_1_3_other C t ht1 5 (by norm_num) (by norm_num)]
              exact h5e
            · rw [count_replace_1_3_other C t ht1 6 (by norm_num) (by norm_num)]
              exact h6e
      · rw [totalCounts]
        simp [Finset.sum_insert]
        rw [count_replace_1_3_one C t ht1, count_replace_1_3_three C t ht1,
          count_replace_1_3_other C t ht1 5 (by norm_num) (by norm_num),
          count_replace_1_3_other C t ht1 6 (by norm_num) (by norm_num)]
        rw [totalCounts] at htot
        simp [Finset.sum_insert] at htot
        omega
  exact ⟨C', hc1', heq, count_replace_1_3_one C t ht1⟩
end N4Code
