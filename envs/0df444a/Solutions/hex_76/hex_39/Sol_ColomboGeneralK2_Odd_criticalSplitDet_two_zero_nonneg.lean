-- Prove2me | solution 1 for ColomboGeneralK2.Odd.criticalSplitDet_two_zero_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:37.339126+00:00
-- url     : https://prove2.me/submissions/d8c74e8b-18ec-4072-b43c-94d8d1bd67a9

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_44.hex_9a.Def_ColomboGeneralK2_OddDegreeZeroBoundary
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_62.hex_8c.Thm_ColomboGeneralK2_Odd_splitDet_self
import Theorems.hex_2f.hex_47.Thm_ColomboGeneralK2_Odd_splitMatrix_self
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_7b.hex_5a.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_one
import Theorems.hex_1d.hex_00.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_three
import Theorems.hex_c9.hex_51.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_two
import Theorems.hex_ce.hex_a2.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_left
import Theorems.hex_bf.hex_bd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_right
import Theorems.hex_a5.hex_86.Thm_ColomboGeneralK2_pairColumnEquiv_left_val
import Theorems.hex_9c.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_right_val
import Theorems.hex_76.hex_79.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_left
import Theorems.hex_72.hex_10.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_right
import Theorems.hex_77.hex_5e.Thm_ColomboGeneralK2_perfectShufflePerm_sign_one
import Theorems.hex_87.hex_43.Thm_ColomboGeneralK2_perfectShufflePerm_sign_three
import Theorems.hex_c9.hex_67.Thm_ColomboGeneralK2_perfectShufflePerm_sign_two
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_ec.hex_eb.Thm_ColomboGeneralK2_sumSideEquiv_inl
import Theorems.hex_9b.hex_41.Thm_ColomboGeneralK2_sumSideEquiv_inr
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splitDet_self
attribute [local simp] ColomboGeneralK2.Odd.splitMatrix_self
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_one
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_three
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_two
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_left
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_right
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_left_val
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_right_val
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_left
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_right
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_one
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_three
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_two
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inl
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inr


section
namespace ColomboGeneralK2.Odd
noncomputable section
private theorem exists_initialStep (a : Fin 4 → Bool)
    (ha : ∀ i j, i < j → a j = true → a i = true) :
    ∃ k : Fin 5, a = initialStep k := by
  by_cases h3 : a 3 = true
  · have h0 : a 0 = true := ha 0 3 (by decide) h3
    have h1 : a 1 = true := ha 1 3 (by decide) h3
    have h2 : a 2 = true := ha 2 3 (by decide) h3
    refine ⟨4, ?_⟩
    funext i
    fin_cases i <;> simp [initialStep, h0, h1, h2, h3]
  · have h3f : a 3 = false := Bool.eq_false_iff.mpr h3
    by_cases h2 : a 2 = true
    · have h0 : a 0 = true := ha 0 2 (by decide) h2
      have h1 : a 1 = true := ha 1 2 (by decide) h2
      refine ⟨3, ?_⟩
      funext i
      fin_cases i <;> simp [initialStep, h0, h1, h2, h3f]
    · have h2f : a 2 = false := Bool.eq_false_iff.mpr h2
      by_cases h1 : a 1 = true
      · have h0 : a 0 = true := ha 0 1 (by decide) h1
        refine ⟨2, ?_⟩
        funext i
        fin_cases i <;> simp [initialStep, h0, h1, h2f, h3f]
      · have h1f : a 1 = false := Bool.eq_false_iff.mpr h1
        by_cases h0 : a 0 = true
        · refine ⟨1, ?_⟩
          funext i
          fin_cases i <;> simp [initialStep, h0, h1f, h2f, h3f]
        · have h0f : a 0 = false := Bool.eq_false_iff.mpr h0
          refine ⟨0, ?_⟩
          funext i
          fin_cases i <;> simp [initialStep, h0f, h1f, h2f, h3f]
private theorem exists_terminalStep (a : Fin 4 → Bool)
    (ha : ∀ i j, i < j → a i = true → a j = true) :
    ∃ k : Fin 5, a = terminalStep k := by
  by_cases h0 : a 0 = true
  · have h1 : a 1 = true := ha 0 1 (by decide) h0
    have h2 : a 2 = true := ha 0 2 (by decide) h0
    have h3 : a 3 = true := ha 0 3 (by decide) h0
    refine ⟨0, ?_⟩
    funext i
    fin_cases i <;> simp [terminalStep, h0, h1, h2, h3]
  · have h0f : a 0 = false := Bool.eq_false_iff.mpr h0
    by_cases h1 : a 1 = true
    · have h2 : a 2 = true := ha 1 2 (by decide) h1
      have h3 : a 3 = true := ha 1 3 (by decide) h1
      refine ⟨1, ?_⟩
      funext i
      fin_cases i <;> simp [terminalStep, h0f, h1, h2, h3]
    · have h1f : a 1 = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : a 2 = true
      · have h3 : a 3 = true := ha 2 3 (by decide) h2
        refine ⟨2, ?_⟩
        funext i
        fin_cases i <;> simp [terminalStep, h0f, h1f, h2, h3]
      · have h2f : a 2 = false := Bool.eq_false_iff.mpr h2
        by_cases h3 : a 3 = true
        · refine ⟨3, ?_⟩
          funext i
          fin_cases i <;> simp [terminalStep, h0f, h1f, h2f, h3]
        · have h3f : a 3 = false := Bool.eq_false_iff.mpr h3
          refine ⟨4, ?_⟩
          funext i
          fin_cases i <;> simp [terminalStep, h0f, h1f, h2f, h3f]
private theorem degreeZeroCutMatrix_det_nonneg :
    ∀ A B C D : Fin 5,
      DegreeZeroAdmissible (initialStep A) (initialStep B)
          (terminalStep C) (terminalStep D) →
        0 ≤ (degreeZeroStepMatrix (initialStep A) (initialStep B)
          (terminalStep C) (terminalStep D)).det := by
  unfold DegreeZeroAdmissible
  decide
end
end ColomboGeneralK2.Odd
end

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {x : Fin (2 * 2) → ℝ}
    (hx : StrictMono x) {s u : Fin 2 → ℝ}
    (hs : StrictMono s) (hu : StrictMono u) (hp : Paired s u) :
    0 ≤ splitDet 0 x s u := by
  let a : Fin 4 → Bool := fun i ↦ decide (x i < s 0)
  let b : Fin 4 → Bool := fun i ↦ decide (x i < s 1)
  let c : Fin 4 → Bool := fun i ↦ decide (u 0 < x i)
  let d : Fin 4 → Bool := fun i ↦ decide (u 1 < x i)
  have hs01 : s 0 < s 1 := hs (by decide)
  have hu01 : u 0 < u 1 := hu (by decide)
  have hp0 : s 0 < u 0 := hp 0
  have hp1 : s 1 < u 1 := hp 1
  have hadm : DegreeZeroAdmissible a b c d := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      change decide (x j < s 0) = true at hj
      change decide (x i < s 0) = true
      exact decide_eq_true (lt_trans (hx hij) (of_decide_eq_true hj))
    · intro i j hij hj
      change decide (x j < s 1) = true at hj
      change decide (x i < s 1) = true
      exact decide_eq_true (lt_trans (hx hij) (of_decide_eq_true hj))
    · intro i j hij hi
      change decide (u 0 < x i) = true at hi
      change decide (u 0 < x j) = true
      exact decide_eq_true (lt_trans (of_decide_eq_true hi) (hx hij))
    · intro i j hij hi
      change decide (u 1 < x i) = true at hi
      change decide (u 1 < x j) = true
      exact decide_eq_true (lt_trans (of_decide_eq_true hi) (hx hij))
    · intro i hi
      change decide (x i < s 0) = true at hi
      change decide (x i < s 1) = true
      exact decide_eq_true (lt_trans (of_decide_eq_true hi) hs01)
    · intro i hi
      change decide (u 1 < x i) = true at hi
      change decide (u 0 < x i) = true
      exact decide_eq_true (lt_trans hu01 (of_decide_eq_true hi))
    · intro i hi
      change decide (x i < s 0) = true at hi
      change decide (u 0 < x i) = false
      exact decide_eq_false (not_lt_of_ge (le_of_lt
        (lt_trans (of_decide_eq_true hi) hp0)))
    · intro i hi
      change decide (x i < s 1) = true at hi
      change decide (u 1 < x i) = false
      exact decide_eq_false (not_lt_of_ge (le_of_lt
        (lt_trans (of_decide_eq_true hi) hp1)))
  rcases exists_initialStep a hadm.1 with ⟨A, hA⟩
  rcases exists_initialStep b hadm.2.1 with ⟨B, hB⟩
  rcases exists_terminalStep c hadm.2.2.1 with ⟨C, hC⟩
  rcases exists_terminalStep d hadm.2.2.2.1 with ⟨D, hD⟩
  have hadmCuts : DegreeZeroAdmissible (initialStep A) (initialStep B)
      (terminalStep C) (terminalStep D) := by
    simpa only [← hA, ← hB, ← hC, ← hD] using hadm
  have hdet : 0 ≤ (degreeZeroStepMatrix a b c d).det := by
    rw [hA, hB, hC, hD]
    exact degreeZeroCutMatrix_det_nonneg A B C D hadmCuts
  have hmatrix :
      splitMatrix 0 x s u =
        (degreeZeroStepMatrix a b c d).map (Int.castRingHom ℝ) := by
    ext i j
    cases hside : (groupedColumnEquiv 2).symm j with
    | inl q =>
        fin_cases q <;>
          simp [splitMatrix, degreeZeroStepMatrix, hside,
            a, b, leftKernel, truncPow, sub_pos]
    | inr q =>
        fin_cases q <;>
          simp [splitMatrix, degreeZeroStepMatrix, hside,
            c, d, rightKernel, truncPow, sub_pos]
  unfold splitDet
  rw [hmatrix]
  have hcast :
      (((degreeZeroStepMatrix a b c d).det : ℤ) : ℝ) =
        ((degreeZeroStepMatrix a b c d).map (Int.castRingHom ℝ)).det :=
    (Int.castRingHom ℝ).map_det (degreeZeroStepMatrix a b c d)
  rw [← hcast]
  exact_mod_cast hdet
end ColomboGeneralK2.Odd
