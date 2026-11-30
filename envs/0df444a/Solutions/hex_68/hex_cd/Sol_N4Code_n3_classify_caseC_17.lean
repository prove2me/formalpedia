-- Prove2me | solution 1 for N4Code.n3_classify_caseC_17
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:15.119532+00:00
-- url     : https://prove2.me/submissions/df5e6ab2-7bf4-451c-a2b9-3e9162452ec6

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_eb.hex_95.Thm_N4Code_n3_class3_equiv
import Theorems.hex_01.hex_5d.Thm_N4Code_n3_columns17_total
import Theorems.hex_d1.hex_a1.Thm_N4Code_n3_137_equiv_135
import Theorems.hex_e9.hex_3a.Thm_N4Code_n3_classIII_157
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_ab.hex_cc.Thm_N4Code_colVal_eq_seven_iff_col7
import Theorems.hex_95.hex_07.Thm_N4Code_columns07_of_colVal_le7
import Theorems.hex_7a.hex_34.Thm_N4Code_exists_col_of_colVal
import Theorems.hex_3b.hex_d3.Thm_N4Code_two_bit_flip


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hcols : ∀ t : Fin 3, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h1pos : 0 < count C 1) (h7pos : 0 < count C 7) :
    InSet3 C ∨ StrictBetter3 C := by
  have h1le : 1 ≤ count C 1 := by omega
  have h7le : 1 ≤ count C 7 := by omega
  rcases exists_col_of_colVal C 1 h1le with ⟨t1, ht1⟩
  rcases exists_col_of_colVal C 7 h7le with ⟨t7, ht7⟩
  have hc1 : C t1 = col1 := (colVal_eq_one_iff_col1 (C t1)).mp ht1
  have hc7 : C t7 = col7 := (colVal_eq_seven_iff_col7 (C t7)).mp ht7
  have htne : t1 ≠ t7 := by
    intro heq
    have hv : colVal (C t1) = 7 := by rw [heq]; exact ht7
    norm_num [ht1] at hv
  let C' : Code 3 := replaceColumn (replaceColumn C t1 col3) t7 col5
  have hsame : ∀ u : Fin 3, u ≠ t1 → u ≠ t7 → C' u = C u := by
    intro u hu1 hu7
    simp [C', replaceColumn, hu1, hu7]
  have h07 : Columns07 C := columns07_of_colVal_le7 C (fun t => (hcols t).2)
  have hb := two_bit_flip C C' t1 t7 htne hc1 hc7 (by simp [C', replaceColumn, htne]) (by simp [C', replaceColumn]) hsame h07
  by_cases hcond : count C 1 = 1 ∧ count C 7 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧
      count C 6 = 0 ∧ (Odd (count C 3) ∨ Odd (count C 5))
  · rcases hcond with ⟨h1eq, h7eq, h2z, h4z, h6z, h35odd⟩
    have h17 := n3_columns17_total C hcols
    have hsum17 : count C 1 + count C 2 + count C 3 + count C 4 + count C 5 + count C 6 + count C 7 = 3 := by
      unfold totalCounts at h17
      simp [Finset.sum_insert] at h17
      omega
    have h35 : count C 3 + count C 5 = 1 := by omega
    rcases h35odd with h3o | h5o
    · rcases h3o with ⟨a, ha⟩
      have h3 : count C 3 = 1 := by omega
      have h5z : count C 5 = 0 := by omega
      have hEq : Equivalent C code135 := n3_137_equiv_135 C h1eq h3 h7eq h5z h2z h4z h6z hcols
      exact Or.inl ⟨code135, hEq, by simp [InOptimal3]⟩
    · rcases h5o with ⟨a, ha⟩
      have h5 : count C 5 = 1 := by omega
      have h3z : count C 3 = 0 := by omega
      have hclass3 : ClassIII C := n3_classIII_157 C h1eq h7eq h5 h3z h6z h2z h4z hcols
      rcases n3_class3_equiv C hclass3 with hEq | hEq
      · exact Or.inl ⟨code135, hEq, by simp [InOptimal3]⟩
      · exact Or.inl ⟨code136, hEq, by simp [InOptimal3]⟩
  · have hstrict : UniversalStrictBetter C' C := hb.2.2.mpr hcond
    exact Or.inr ⟨C', hstrict⟩
end N4Code
