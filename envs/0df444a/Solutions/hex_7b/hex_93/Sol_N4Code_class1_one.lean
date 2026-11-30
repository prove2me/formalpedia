-- Prove2me | solution 1 for N4Code.class1_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:43:48.07192+00:00
-- url     : https://prove2.me/submissions/f9447ef3-dd2a-4078-a5c4-1aa8be80a31b

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_ba.hex_38.Thm_N4Code_argminType_eq_col3
import Theorems.hex_e6.hex_2d.Thm_N4Code_argminType_eq_col5
import Theorems.hex_c9.hex_c6.Thm_N4Code_argminType_eq_col6
import Theorems.hex_71.hex_a8.Thm_N4Code_classI_hyps
import Theorems.hex_80.hex_75.Thm_N4Code_class1_one_col3_strict
import Theorems.hex_15.hex_9f.Thm_N4Code_class1_one_col3_strict_eq
import Theorems.hex_de.hex_03.Thm_N4Code_class1_one_col3_strict_zero
import Theorems.hex_63.hex_44.Thm_N4Code_class1_one_col5_strict
import Theorems.hex_60.hex_e1.Thm_N4Code_no_classI_count1_distinct_n3
import Theorems.hex_ff.hex_18.Thm_N4Code_class1_one_col6_strict
import Theorems.hex_ac.hex_43.Thm_N4Code_class1_hpos56_of_count1
import Theorems.hex_62.hex_3b.Thm_N4Code_class1_hpos56_of_c3zero
import Theorems.hex_f1.hex_ed.Thm_N4Code_class1_hpos35_of_count1

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (hdist : DistinctRows C) (h : ClassI C)
    (h1 : count C 1 = 1) (h0 : C t = col1) :
    let C' := replaceColumn C t (argminType C)
    (n ≠ 3 → UniversalStrictBetter C' C) ∧ (n = 3 → UniversalEqual C' C) := by
  rcases classI_hyps C h with ⟨htypes, hpar35, hpar36, hpar53, htotal⟩
  constructor
  · intro _hn3
    by_cases h3min : count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6
    · -- argmin = col3
      have harg : argminType C = col3 := argminType_eq_col3 C h3min
      by_cases hz : count C 3 = 0
      · have hpos56 : 2 ≤ count C 5 + count C 6 :=
          class1_hpos56_of_c3zero C htypes hpar53 hpar36 hz hdist
        have hdom : UniversalStrictBetter (replaceColumn C t col3) C :=
          class1_one_col3_strict_zero C t htypes h1 h0 hpar35 hpar36 hpar53
            h3min.1 h3min.2 htotal hz hpos56
        simpa [harg] using hdom
      · have hpos : 0 < count C 3 := by omega
        by_cases heq : count C 3 = count C 6
        · have hdom : UniversalStrictBetter (replaceColumn C t col3) C :=
            class1_one_col3_strict_eq C t htypes h1 h0 hpar35 hpar36 hpar53
              h3min.1 h3min.2 htotal hpos heq
          simpa [harg] using hdom
        · have hlt : count C 3 < count C 6 := by omega
          have hdom : UniversalStrictBetter (replaceColumn C t col3) C :=
            class1_one_col3_strict C t htypes h1 h0 hpar35 hpar36 hpar53
              h3min.1 h3min.2 htotal hpos hlt
          simpa [harg] using hdom
    · -- argmin ≠ 3
      by_cases h56 : count C 5 ≤ count C 6
      · -- argmin = col5
        have harg : argminType C = col5 := argminType_eq_col5 C h3min h56
        have hpos56 : 2 ≤ count C 5 + count C 6 :=
          class1_hpos56_of_count1 C htypes hpar35 h56 hdist
        have hdom : UniversalStrictBetter (replaceColumn C t col5) C :=
          class1_one_col5_strict C t htypes h1 h0 hpar35 hpar36 hpar53 htotal h3min h56 hpos56
        simpa [harg] using hdom
      · -- argmin = col6
        have harg : argminType C = col6 := argminType_eq_col6 C h3min h56
        have h65 : count C 6 < count C 5 := Nat.lt_of_not_ge h56
        have h56c : count C 6 ≤ count C 5 := le_of_lt h65
        have h36c : count C 6 ≤ count C 3 := by
          by_contra hnot
          have h36gt : count C 3 < count C 6 := Nat.lt_of_not_ge hnot
          have h35lt : count C 3 < count C 5 := lt_trans h36gt h65
          exact h3min ⟨le_of_lt h35lt, le_of_lt h36gt⟩
        have hpos35 : 2 ≤ count C 3 + count C 5 :=
          class1_hpos35_of_count1 C hpar53 h65
        have hdom : UniversalStrictBetter (replaceColumn C t col6) C :=
          class1_one_col6_strict C t h h1 h0 h36c h56c hpos35
        simpa [harg] using hdom
  · intro hn3
    subst n
    exact (no_classI_count1_distinct_n3 C hdist h h1).elim
end N4Code
