-- Prove2me | solution 1 for N4Code.lm_case1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:39.037044+00:00
-- url     : https://prove2.me/submissions/2ea42a50-cd6a-4546-a568-386fa42abfb6

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_b5.hex_c1.Thm_N4Code_exists_col1_of_count_pos
import Theorems.hex_74.hex_3e.Thm_N4Code_types_1356_of_totalCounts
import Theorems.hex_00.hex_11.Thm_N4Code_hammingDist_row2_row3_of_types1356
import Theorems.hex_83.hex_a6.Thm_N4Code_rowPermutedCode_equiv
import Theorems.hex_78.hex_d0.Thm_N4Code_row_rowPermutedCode
import Theorems.hex_1a.hex_5b.Thm_N4Code_totalCounts_rowPermutedCode_into
import Theorems.hex_06.hex_3d.Thm_N4Code_hammingDist_row0_row3_of_types1356
import Theorems.hex_e4.hex_e8.Thm_N4Code_hammingDist_row1_row3_of_types1356
import Theorems.hex_9c.hex_84.Thm_N4Code_Columns07_of_types_1356
import Theorems.hex_b0.hex_98.Thm_N4Code_swapRows02Code_equiv
import Theorems.hex_3f.hex_da.Thm_N4Code_count_swapRows02Code
import Theorems.hex_69.hex_04.Thm_N4Code_hammingDist_row2_row3_swapRows02
import Theorems.hex_90.hex_a9.Thm_N4Code_totalCounts_swapRows02Code_1356
import Theorems.hex_c8.hex_7c.Thm_N4Code_not_even_three_weights_imp_class1_parity
import Theorems.hex_fe.hex_18.Thm_N4Code_noStrict_of_equiv
import Theorems.hex_45.hex_2e.Thm_N4Code_lm_case1_wC_even
import Theorems.hex_d2.hex_0b.Thm_N4Code_count_pos_of_colVal
import Theorems.hex_6f.hex_ce.Thm_N4Code_equivalent_refl
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (C : Code n)
    (htot : totalCounts C {1,3,5,6} = n) (h1pos : 0 < count C 1)
    (hnoStrict : ∀ D : Code n, UniversalStrictBetter D C → False) :
    ∃ C' : Code n, Equivalent C C' ∧ (ClassI C' ∨ ClassII C' ∨ ClassIII C') := by
  by_cases hci : ClassI C
  · exact ⟨C, equivalent_refl C, Or.inl hci⟩
  · have hone : Even (hammingDist (row0 C) (row3 C)) ∨
      Even (hammingDist (row2 C) (row3 C)) ∨
      Even (hammingDist (row1 C) (row3 C)) := by
      by_contra hnot
      have hnA : ¬ Even (hammingDist (row0 C) (row3 C)) := fun hA => hnot (Or.inl hA)
      have hnB : ¬ Even (hammingDist (row2 C) (row3 C)) := fun hB => hnot (Or.inr (Or.inl hB))
      have hnC : ¬ Even (hammingDist (row1 C) (row3 C)) := fun hC => hnot (Or.inr (Or.inr hC))
      have htypes : ∀ t : Fin n, colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 :=
        types_1356_of_totalCounts C htot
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
      exact hci ⟨hpar.1, hpar.2, htot⟩
    rcases hone with hA | hB | hC
    · -- w(c₁⊕c₄) even: transport via swap02 (types 3↔6)
      let D : Code n := swapRows02Code C
      have hEq : Equivalent C D := swapRows02Code_equiv C
      have hnoStrictD : ∀ D' : Code n, UniversalStrictBetter D' D → False :=
        noStrict_of_equiv hnoStrict hEq
      have h07C : Columns07 C := Columns07_of_types_1356 C htot
      have htotD : totalCounts D {1,3,5,6} = n := totalCounts_swapRows02Code_1356 C h07C htot
      have h1posD : 0 < count D 1 := by
        rw [count_swapRows02Code C h07C 1]
        simp [swapVal02]
        exact h1pos
      have hwCD : Even (hammingDist (row2 D) (row3 D)) := by
        rw [hammingDist_row2_row3_swapRows02 C]
        exact hA
      rcases lm_case1_wC_even D htotD h1posD hwCD hnoStrictD with ⟨C'', hEqD, hcl⟩
      exact ⟨C'', equivalent_trans hEq hEqD, hcl⟩
    · -- w(c₃⊕c₄) even: direct
      exact lm_case1_wC_even C htot h1pos hB hnoStrict
    · -- w(c₂⊕c₄) even: transport via rho15 (types 3↔5)
      let D : Code n := rowPermutedCode rho15 C
      have hEq : Equivalent C D := rowPermutedCode_equiv rho15 C
      have hnoStrictD : ∀ D' : Code n, UniversalStrictBetter D' D → False :=
        noStrict_of_equiv hnoStrict hEq
      have htotD : totalCounts D {1,3,5,6} = n := by
        exact totalCounts_rowPermutedCode_into rho15 C ({1,3,5,6} : Finset ℕ) ({1,3,5,6} : Finset ℕ) htot
          (fun t => by
            rcases types_1356_of_totalCounts C htot t with h1 | h3 | h5 | h6
            · simp [h1]
            · simp [h3]
            · simp [h5]
            · simp [h6])
          (by
            intro v hv
            simp [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl <;> decide)
      have h1posD : 0 < count D 1 := by
        rcases exists_col1_of_count_pos C (by omega : 1 ≤ count C 1) with ⟨t, ht1⟩
        have hc : D t = col1 := by
          change rowPermute rho15 (C t) = col1
          rw [ht1]
          decide
        exact count_pos_of_colVal D t (by rw [hc]; decide)
      have hwCD : Even (hammingDist (row2 D) (row3 D)) := by
        change Even (hammingDist (row (rowPermutedCode rho15 C) 2) (row (rowPermutedCode rho15 C) 3))
        rw [row_rowPermutedCode rho15 C 2, row_rowPermutedCode rho15 C 3]
        rw [show rho15 2 = (1 : Fin 4) by decide, show rho15 3 = (3 : Fin 4) by decide]
        exact hC
      rcases lm_case1_wC_even D htotD h1posD hwCD hnoStrictD with ⟨C'', hEqD, hcl⟩
      exact ⟨C'', equivalent_trans hEq hEqD, hcl⟩
end N4Code
