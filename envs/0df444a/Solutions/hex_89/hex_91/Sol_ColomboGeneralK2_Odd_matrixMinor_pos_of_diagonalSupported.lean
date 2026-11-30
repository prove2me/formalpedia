-- Prove2me | solution 1 for ColomboGeneralK2.Odd.matrixMinor_pos_of_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:21.156331+00:00
-- url     : https://prove2.me/submissions/1ad62fec-7fd0-44af-b76f-5e339f1f4ffa

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_07.hex_55.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_zero
import Theorems.hex_1f.hex_1b.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_one_of_diagonalSupported
import Theorems.hex_43.hex_69.Thm_ColomboGeneralK2_Odd_columnGap_plucker_step_of_superdiag_pos
import Theorems.hex_c5.hex_f7.Thm_ColomboGeneralK2_Odd_superdiag_zero_lower_order_step
import Theorems.hex_fb.hex_db.Thm_ColomboGeneralK2_Odd_subdiag_zero_lower_order_step
import Theorems.hex_a0.hex_02.Thm_ColomboGeneralK2_Odd_rowGap_plucker_step_of_subdiag_pos
import Theorems.hex_ca.hex_0a.Thm_ColomboGeneralK2_Odd_matrixMinor_pos_of_no_adjacent_gaps
import Theorems.hex_15.hex_ee.Thm_ColomboGeneralK2_Odd_MonotoneColumnIntervalSupport_entry_nonneg


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c k : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (hsolid : SupportedSolidMinorsPositive S)
    (rows : Fin k ↪o Fin r) (cols : Fin k ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols) :
    0 < matrixMinor A rows cols := by
  induction k using Nat.strong_induction_on with
  | h k orderIH =>
      cases k with
      | zero => exact matrixMinor_pos_zero A rows cols
      | succ k =>
          cases k with
          | zero => exact matrixMinor_pos_one_of_diagonalSupported S rows cols hsupp
          | succ n =>
              let P : Nat → Prop := fun d ↦
                ∀ (subRows : Fin (n + 2) ↪o Fin r)
                  (subCols : Fin (n + 2) ↪o Fin c),
                  embeddingDispersion subRows + embeddingDispersion subCols = d →
                  DiagonalSupported S subRows subCols →
                    0 < matrixMinor A subRows subCols
              have hP : P (embeddingDispersion rows + embeddingDispersion cols) := by
                refine Nat.strong_induction_on (p := P)
                  (embeddingDispersion rows + embeddingDispersion cols) ?_
                intro d dispIH subRows subCols hd hsubSupp
                by_cases hsuperZero : ∃ t : Fin (n + 1),
                    A (subRows t.castSucc) (subCols t.succ) = 0
                · obtain ⟨t, ht⟩ := hsuperZero
                  apply superdiag_zero_lower_order_step S subRows subCols hsubSupp t ht
                  intro l hl lowerRows lowerCols hlowerSupp
                  exact orderIH l (by omega) lowerRows lowerCols hlowerSupp
                · have hsuper : ∀ t : Fin (n + 1),
                      0 < A (subRows t.castSucc) (subCols t.succ) := by
                    intro t
                    exact lt_of_le_of_ne (S.entry_nonneg _ _)
                      (Ne.symm (fun hz ↦ hsuperZero ⟨t, hz⟩))
                  by_cases hcolGap : HasAdjacentGap subCols
                  · obtain ⟨i, hi⟩ := hcolGap
                    apply columnGap_plucker_step_of_superdiag_pos S subRows subCols
                      hsubSupp hsuper i hi
                    · intro l hl lowerRows lowerCols hlowerSupp
                      exact orderIH l (by omega) lowerRows lowerCols hlowerSupp
                    · intro smallerCols hlt hsmallerSupp
                      exact dispIH
                        (embeddingDispersion subRows + embeddingDispersion smallerCols)
                        (by omega) subRows smallerCols rfl hsmallerSupp
                  · by_cases hrowGap : HasAdjacentGap subRows
                    · obtain ⟨i, hi⟩ := hrowGap
                      by_cases hsubZero : ∃ t : Fin (n + 1),
                          A (subRows t.succ) (subCols t.castSucc) = 0
                      · obtain ⟨t, ht⟩ := hsubZero
                        apply subdiag_zero_lower_order_step S subRows subCols
                          hsubSupp t ht
                        intro l hl lowerRows lowerCols hlowerSupp
                        exact orderIH l (by omega) lowerRows lowerCols hlowerSupp
                      · have hsubdiag : ∀ t : Fin (n + 1),
                            0 < A (subRows t.succ) (subCols t.castSucc) := by
                          intro t
                          exact lt_of_le_of_ne (S.entry_nonneg _ _)
                            (Ne.symm (fun hz ↦ hsubZero ⟨t, hz⟩))
                        apply rowGap_plucker_step_of_subdiag_pos S subRows subCols
                          hsubSupp hsubdiag i hi
                        · intro l hl lowerRows lowerCols hlowerSupp
                          exact orderIH l (by omega) lowerRows lowerCols hlowerSupp
                        · intro smallerRows hlt hsmallerSupp
                          exact dispIH
                            (embeddingDispersion smallerRows + embeddingDispersion subCols)
                            (by omega) smallerRows subCols rfl hsmallerSupp
                    · exact matrixMinor_pos_of_no_adjacent_gaps S hsolid
                        subRows subCols hsubSupp hrowGap hcolGap
              exact hP rows cols rfl hsupp
end ColomboGeneralK2.Odd
