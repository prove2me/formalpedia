-- Prove2me | solution 1 for N4Code.classI_count1_not_optimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:06:45.148306+00:00
-- url     : https://prove2.me/submissions/5038ded5-bcfb-48c1-993b-36512fec545b

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_82.hex_c3.Thm_N4Code_classI_count1_duplicate_cases
import Theorems.hex_04.hex_cc.Thm_N4Code_strict_better_col1_col3_to_col5
import Theorems.hex_54.hex_ce.Thm_N4Code_strict_better_col1_col5_to_col3
import Theorems.hex_b0.hex_14.Thm_N4Code_strict_better_col1_col6_to_col3
import Theorems.hex_7b.hex_93.Thm_N4Code_class1_one
import Theorems.hex_71.hex_a8.Thm_N4Code_classI_hyps
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_47.hex_c8.Thm_N4Code_count_ge_two_of_two
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (hn : n > 3) {C : Code n}
    (h : ClassI C) (h1 : count C 1 = 1) :
    ∃ D : Code n, UniversalStrictBetter D C := by
  rcases classI_hyps C h with ⟨htypes, _hpar35, _hpar36, _hpar53, htotal⟩
  rcases exists_col1_of_count_pos C (by rw [h1]) with ⟨t, ht⟩
  by_cases hdist : DistinctRows C
  · exact ⟨replaceColumn C t (argminType C),
      (class1_one C t hdist h h1 ht).1 (by omega : n ≠ 3)⟩
  · rcases classI_count1_duplicate_cases h h1 hdist with h56 | h36 | h35
    · rcases h56 with ⟨h5z, h6z⟩
      have hall : ∀ u : Fin n, u ≠ t → C u = col3 := by
        intro u hu
        rcases htypes u with h1' | h3' | h5' | h6'
        · have hge2 : 2 ≤ count C 1 :=
            count_ge_two_of_two C 1 t u (Ne.symm hu) (by rw [ht]; decide) h1'
          omega
        · exact (colVal_eq_three_iff_col3 (C u)).1 h3'
        · have hp : 1 ≤ count C 5 := count_pos_of_colVal C u h5'
          omega
        · have hp : 1 ≤ count C 6 := count_pos_of_colVal C u h6'
          omega
      exact strict_better_col1_col3_to_col5 (by omega : 2 ≤ n) C t ht hall
    · rcases h36 with ⟨h3z, h6z⟩
      have hall : ∀ u : Fin n, u ≠ t → C u = col5 := by
        intro u hu
        rcases htypes u with h1' | h3' | h5' | h6'
        · have hge2 : 2 ≤ count C 1 :=
            count_ge_two_of_two C 1 t u (Ne.symm hu) (by rw [ht]; decide) h1'
          omega
        · have hp : 1 ≤ count C 3 := count_pos_of_colVal C u h3'
          omega
        · exact (colVal_eq_five_iff_col5 (C u)).1 h5'
        · have hp : 1 ≤ count C 6 := count_pos_of_colVal C u h6'
          omega
      exact strict_better_col1_col5_to_col3 (by omega : 2 ≤ n) C t ht hall
    · rcases h35 with ⟨h3z, h5z⟩
      have hall : ∀ u : Fin n, u ≠ t → C u = col6 := by
        intro u hu
        rcases htypes u with h1' | h3' | h5' | h6'
        · have hge2 : 2 ≤ count C 1 :=
            count_ge_two_of_two C 1 t u (Ne.symm hu) (by rw [ht]; decide) h1'
          omega
        · have hp : 1 ≤ count C 3 := count_pos_of_colVal C u h3'
          omega
        · have hp : 1 ≤ count C 5 := count_pos_of_colVal C u h5'
          omega
        · exact (colVal_eq_six_iff_col6 (C u)).1 h6'
      exact strict_better_col1_col6_to_col3 (by omega : 2 ≤ n) C t ht hall
end N4Code
