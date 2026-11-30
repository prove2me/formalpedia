-- Prove2me | solution 1 for N4Code.classI_descend_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:52:01.584977+00:00
-- url     : https://prove2.me/submissions/d52207a0-eaae-4e88-a783-b7e9309cc99f

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_5a.hex_52.Thm_N4Code_count_replace_argmin_1
import Theorems.hex_bd.hex_89.Thm_N4Code_classI_replace_col3_is_classII
import Theorems.hex_78.hex_b9.Thm_N4Code_Equivalent_swap12Code
import Theorems.hex_1c.hex_65.Thm_N4Code_Equivalent_swap36Code
import Theorems.hex_e4.hex_19.Thm_N4Code_argminType_is_type
import Theorems.hex_b6.hex_75.Thm_N4Code_class2_to_class1
import Theorems.hex_71.hex_a8.Thm_N4Code_classI_hyps
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_65.hex_17.Thm_N4Code_count_replace_eq
import Theorems.hex_05.hex_d0.Thm_N4Code_count_replace_inc
import Theorems.hex_1d.hex_0a.Thm_N4Code_count_swap12Code
import Theorems.hex_56.hex_51.Thm_N4Code_count_swap12Code_five
import Theorems.hex_6e.hex_c9.Thm_N4Code_count_swap12Code_one
import Theorems.hex_8c.hex_c1.Thm_N4Code_count_swap12Code_six
import Theorems.hex_b4.hex_85.Thm_N4Code_count_swap36Code_five
import Theorems.hex_91.hex_18.Thm_N4Code_count_swap36Code_one
import Theorems.hex_f7.hex_1c.Thm_N4Code_count_swap36Code_six
import Theorems.hex_e1.hex_1f.Thm_N4Code_count_swap36Code_three
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
import Theorems.hex_7f.hex_fe.Thm_N4Code_universalBetter_of_equal_left
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent
import Theorems.hex_19.hex_a2.Thm_N4Code_universalEqual_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (_hn : n > 3)
    (hcond : ∀ C : Code n, ClassI C → count C 1 ≥ 3 → ∀ t : Fin n, C t = col1 →
      UniversalBetter (replaceColumn C t (argminType C)) C)
    {C : Code n} (h : ClassI C) (hge3 : 3 ≤ count C 1) :
    ∃ C2 : Code n, ClassI C2 ∧ count C2 1 = count C 1 - 2 ∧ UniversalBetter C2 C := by
  rcases classI_hyps C h with ⟨htypes, _hpar35, _hpar36, _hpar53, htotal⟩
  rcases exists_col1_of_count_pos C (by omega : 1 ≤ count C 1) with ⟨t, ht⟩
  let C1 : Code n := replaceColumn C t (argminType C)
  have htypesC1 : ∀ u : Fin n, colVal (C1 u) = 1 ∨ colVal (C1 u) = 3 ∨
      colVal (C1 u) = 5 ∨ colVal (C1 u) = 6 := by
    intro u
    by_cases hu : u = t
    · subst u
      rcases argminType_is_type C with h3 | h5 | h6
      · simp [C1, replaceColumn, h3]
      · simp [C1, replaceColumn, h5]
      · simp [C1, replaceColumn, h6]
    · simpa [C1, replaceColumn, hu] using htypes u
  rcases argminType_is_type C with harg3 | harg5 | harg6
  · -- argmin = col3: the replacement itself is Class-II
    have harg : argminType C = col3 := (colVal_eq_three_iff_col3 (argminType C)).mp harg3
    have hC1 : ClassII C1 := by
      simpa [C1, harg] using classI_replace_col3_is_classII C t h hge3 ht
    rcases class2_to_class1 C1 hC1 with ⟨C2, hC2, hEq21, hc2⟩
    have hb1 : UniversalBetter C1 C := by simpa [C1, harg] using hcond C h hge3 t ht
    have hb2 : UniversalBetter C2 C := universalBetter_of_equal_left C2 C1 C hEq21 hb1
    refine ⟨C2, hC2, ?_, hb2⟩
    have hc1' : count C1 1 = count C 1 - 1 := by
      simpa [C1, harg] using count_replace_argmin_1 C t ht
    rw [hc2, hc1']
    omega
  · -- argmin = col5: the 3↔5 role swap of the replacement is Class-II
    have harg : argminType C = col5 := (colVal_eq_five_iff_col5 (argminType C)).mp harg5
    let D : Code n := swap12Code C1
    have hc1_1 : count C1 1 = count C 1 - 1 := by
      simpa [C1, harg] using count_replace_argmin_1 C t ht
    have hc1_3 : count C1 3 = count C 3 := by
      simpa [C1, harg] using count_replace_eq C t col5 3 (by rw [ht]; decide) (by decide)
    have hc1_5 : count C1 5 = count C 5 + 1 := by
      simpa [C1, harg] using count_replace_inc C t col5 5 (by rw [ht]; decide) (by decide)
    have hc1_6 : count C1 6 = count C 6 := by
      simpa [C1, harg] using count_replace_eq C t col5 6 (by rw [ht]; decide) (by decide)
    have hD_1 : count D 1 = count C 1 - 1 := by
      simpa [D] using (count_swap12Code_one C1 htypesC1).trans hc1_1
    have hD_3 : count D 3 = count C 5 + 1 := by
      simpa [D] using (count_swap12Code C1 htypesC1).trans hc1_5
    have hD_5 : count D 5 = count C 3 := by
      simpa [D] using (count_swap12Code_five C1 htypesC1).trans hc1_3
    have hD_6 : count D 6 = count C 6 := by
      simpa [D] using (count_swap12Code_six C1 htypesC1).trans hc1_6
    have hD : ClassII D := by
      rcases h with ⟨hodd1, hpar, htotal'⟩
      constructor
      · rw [hD_1]
        rcases hodd1 with ⟨k, hk⟩
        rw [hk]
        omega
      · constructor
        · rw [totalCounts]
          simp [Finset.sum_insert]
          rw [hD_1, hD_3, hD_5, hD_6]
          rw [totalCounts] at htotal'
          simp [Finset.sum_insert] at htotal'
          omega
        · rcases hpar with hEven | hOdd
          · right
            constructor
            · rcases hodd1 with ⟨k, hk⟩
              rw [hD_1, hk]
              exact ⟨k, by omega⟩
            · constructor
              · rcases hEven.2.1 with ⟨a, ha⟩
                rw [hD_3, ha]
                exact ⟨a, by omega⟩
              · constructor
                · rw [hD_5]; exact hEven.1
                · rw [hD_6]; exact hEven.2.2
          · left
            constructor
            · rcases hodd1 with ⟨k, hk⟩
              rw [hD_1, hk]
              exact ⟨k, by omega⟩
            · constructor
              · rcases hOdd.2.1 with ⟨a, ha⟩
                rw [hD_3, ha]
                exact ⟨a + 1, by omega⟩
              · constructor
                · rw [hD_5]; exact hOdd.1
                · rw [hD_6]; exact hOdd.2.2
    rcases class2_to_class1 D hD with ⟨C2, hC2, hEq21, hc2⟩
    have hb1 : UniversalBetter C1 C := by simpa [C1, harg] using hcond C h hge3 t ht
    have hEqD : UniversalEqual D C1 := universalEqual_of_equivalent C1 D (Equivalent_swap12Code C1)
    have hEq2 : UniversalEqual C2 C1 := universalEqual_trans hEq21 hEqD
    have hb2 : UniversalBetter C2 C := universalBetter_of_equal_left C2 C1 C hEq2 hb1
    refine ⟨C2, hC2, ?_, hb2⟩
    rw [hc2, hD_1]
    omega
  · -- argmin = col6: the 3↔6 role swap of the replacement is Class-II
    have harg : argminType C = col6 := (colVal_eq_six_iff_col6 (argminType C)).mp harg6
    let D : Code n := swap36Code C1
    have hc1_1 : count C1 1 = count C 1 - 1 := by
      simpa [C1, harg] using count_replace_argmin_1 C t ht
    have hc1_3 : count C1 3 = count C 3 := by
      simpa [C1, harg] using count_replace_eq C t col6 3 (by rw [ht]; decide) (by decide)
    have hc1_5 : count C1 5 = count C 5 := by
      simpa [C1, harg] using count_replace_eq C t col6 5 (by rw [ht]; decide) (by decide)
    have hc1_6 : count C1 6 = count C 6 + 1 := by
      simpa [C1, harg] using count_replace_inc C t col6 6 (by rw [ht]; decide) (by decide)
    have hD_1 : count D 1 = count C 1 - 1 := by
      simpa [D] using (count_swap36Code_one C1 htypesC1).trans hc1_1
    have hD_3 : count D 3 = count C 6 + 1 := by
      simpa [D] using (count_swap36Code_three C1 htypesC1).trans hc1_6
    have hD_5 : count D 5 = count C 5 := by
      simpa [D] using (count_swap36Code_five C1 htypesC1).trans hc1_5
    have hD_6 : count D 6 = count C 3 := by
      simpa [D] using (count_swap36Code_six C1 htypesC1).trans hc1_3
    have hD : ClassII D := by
      rcases h with ⟨hodd1, hpar, htotal'⟩
      constructor
      · rw [hD_1]
        rcases hodd1 with ⟨k, hk⟩
        rw [hk]
        omega
      · constructor
        · rw [totalCounts]
          simp [Finset.sum_insert]
          rw [hD_1, hD_3, hD_5, hD_6]
          rw [totalCounts] at htotal'
          simp [Finset.sum_insert] at htotal'
          omega
        · rcases hpar with hEven | hOdd
          · right
            constructor
            · rcases hodd1 with ⟨k, hk⟩
              rw [hD_1, hk]
              exact ⟨k, by omega⟩
            · constructor
              · rcases hEven.2.2 with ⟨a, ha⟩
                rw [hD_3, ha]
                exact ⟨a, by omega⟩
              · constructor
                · rw [hD_5]; exact hEven.2.1
                · rw [hD_6]; exact hEven.1
          · left
            constructor
            · rcases hodd1 with ⟨k, hk⟩
              rw [hD_1, hk]
              exact ⟨k, by omega⟩
            · constructor
              · rcases hOdd.2.2 with ⟨a, ha⟩
                rw [hD_3, ha]
                exact ⟨a + 1, by omega⟩
              · constructor
                · rw [hD_5]; exact hOdd.2.1
                · rw [hD_6]; exact hOdd.1
    rcases class2_to_class1 D hD with ⟨C2, hC2, hEq21, hc2⟩
    have hb1 : UniversalBetter C1 C := by simpa [C1, harg] using hcond C h hge3 t ht
    have hEqD : UniversalEqual D C1 :=
      universalEqual_of_equivalent C1 D (Equivalent_swap36Code C1 htypesC1)
    have hEq2 : UniversalEqual C2 C1 := universalEqual_trans hEq21 hEqD
    have hb2 : UniversalBetter C2 C := universalBetter_of_equal_left C2 C1 C hEq2 hb1
    refine ⟨C2, hC2, ?_, hb2⟩
    rw [hc2, hD_1]
    omega
end N4Code
