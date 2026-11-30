-- Prove2me | solution 1 for N4Code.n3_classify_caseB_analysis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:14.619862+00:00
-- url     : https://prove2.me/submissions/d0e7b4c6-a74b-4105-ad36-3a1093a2fbaf

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_eb.hex_95.Thm_N4Code_n3_class3_equiv
import Theorems.hex_a6.hex_a4.Thm_N4Code_n3_classify_class1
import Theorems.hex_19.hex_7e.Thm_N4Code_n3_classify_class2
import Theorems.hex_46.hex_bd.Thm_N4Code_n3_135_equiv_136
import Theorems.hex_c2.hex_2e.Thm_N4Code_n3_156_equiv_136
import Theorems.hex_79.hex_73.Thm_N4Code_n3_strict_115
import Theorems.hex_c5.hex_84.Thm_N4Code_n3_strict_116
import Theorems.hex_54.hex_c2.Thm_N4Code_equiv_11x_of_counts
import Theorems.hex_0d.hex_b7.Thm_N4Code_n3_classI_133
import Theorems.hex_05.hex_a4.Thm_N4Code_n3_classI_155
import Theorems.hex_da.hex_4b.Thm_N4Code_n3_classI_166
import Theorems.hex_d5.hex_a0.Thm_N4Code_n3_classI_111
import Theorems.hex_47.hex_f7.Thm_N4Code_n3_classII_113
import Theorems.hex_05.hex_89.Thm_N4Code_n3_classIII_136
import Theorems.hex_f2.hex_f8.Thm_N4Code_n3_types_115
import Theorems.hex_30.hex_b7.Thm_N4Code_n3_types_116
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (C : Code 3)
    (hcols : ∀ t : Fin 3, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6)
    (h1pos : 0 < count C 1) :
    InSet3 C ∨ StrictBetter3 C := by
  have htot : totalCounts C ({1, 3, 5, 6} : Finset ℕ) = 3 := by
    unfold totalCounts count
    rw [Finset.sum_comm]
    calc
      (∑ t : Fin 3, ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), if colVal (C t) = i then 1 else 0)
          = ∑ t : Fin 3, (1 : ℕ) := by
            apply Finset.sum_congr rfl
            intro t _
            rcases hcols t with hv1 | hv3 | hv5 | hv6
            · simp [hv1]
            · simp [hv3]
            · simp [hv5]
            · simp [hv6]
      _ = 3 := by simp
  have hsum : count C 1 + count C 3 + count C 5 + count C 6 = 3 := by
    unfold totalCounts at htot
    simp [Finset.sum_insert] at htot
    omega
  have h1cases : count C 1 = 1 ∨ count C 1 = 2 ∨ count C 1 = 3 := by omega
  rcases h1cases with h1 | h1 | h1
  · have h356 : count C 3 + count C 5 + count C 6 = 2 := by omega
    by_cases h3z : count C 3 = 0
    · by_cases h5z : count C 5 = 0
      · have h6 : count C 6 = 2 := by omega
        exact Or.inr (n3_classify_class1 C (n3_classI_166 C h1 h3z h5z h6))
      · by_cases h6z : count C 6 = 0
        · have h5 : count C 5 = 2 := by omega
          exact Or.inr (n3_classify_class1 C (n3_classI_155 C h1 h3z h5 h6z))
        · have h5 : count C 5 = 1 := by omega
          have h6 : count C 6 = 1 := by omega
          have hEq : Equivalent C code136 := n3_156_equiv_136 C h1 h5 h6 h3z hcols
          exact Or.inl ⟨code136, hEq, by simp [InOptimal3]⟩
    · by_cases h6z : count C 6 = 0
      · by_cases h5z : count C 5 = 0
        · have h3 : count C 3 = 2 := by omega
          exact Or.inr (n3_classify_class1 C (n3_classI_133 C h1 h3 h5z h6z))
        · have h3 : count C 3 = 1 := by omega
          have h5 : count C 5 = 1 := by omega
          have hEq : Equivalent C code136 := n3_135_equiv_136 C h1 h3 h5 h6z hcols
          exact Or.inl ⟨code136, hEq, by simp [InOptimal3]⟩
      · have h3 : count C 3 = 1 := by omega
        have h6 : count C 6 = 1 := by omega
        rcases n3_class3_equiv C (n3_classIII_136 C h1 h3 h6 hcols) with hEq | hEq
        · exact Or.inl ⟨code135, hEq, by simp [InOptimal3]⟩
        · exact Or.inl ⟨code136, hEq, by simp [InOptimal3]⟩
  · have h356 : count C 3 + count C 5 + count C 6 = 1 := by omega
    by_cases h3z : count C 3 = 0
    · by_cases h5z : count C 5 = 0
      · have h6 : count C 6 = 1 := by omega
        have hEq : Equivalent C code116 := equiv_11x_of_counts C col6 6
          (fun c hc => (colVal_eq_six_iff_col6 c).mp hc) (by decide) (by norm_num) h1 h6 (n3_types_116 C hcols h3z h5z)
        exact Or.inr ⟨code335, universalStrictBetter_of_eq_left n3_strict_116
          (universalEqual_of_equivalent C code116 hEq)⟩
      · by_cases h6z : count C 6 = 0
        · have h5 : count C 5 = 1 := by omega
          have hEq : Equivalent C code115 := equiv_11x_of_counts C col5 5
            (fun c hc => (colVal_eq_five_iff_col5 c).mp hc) (by decide) (by norm_num) h1 h5 (n3_types_115 C hcols h3z h6z)
          exact Or.inr ⟨code335, universalStrictBetter_of_eq_left n3_strict_115
            (universalEqual_of_equivalent C code115 hEq)⟩
        · exfalso
          omega
    · have h3 : count C 3 = 1 := by omega
      exact Or.inr (n3_classify_class2 C (n3_classII_113 C h1 h3 (by omega) (by omega)))
  · have h3z : count C 3 = 0 := by omega
    have h5z : count C 5 = 0 := by omega
    have h6z : count C 6 = 0 := by omega
    exact Or.inr (n3_classify_class1 C (n3_classI_111 C h1 h3z h5z h6z))
end N4Code
