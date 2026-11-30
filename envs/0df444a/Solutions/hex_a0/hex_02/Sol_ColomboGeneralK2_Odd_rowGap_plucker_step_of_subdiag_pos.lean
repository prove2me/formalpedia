-- Prove2me | solution 1 for ColomboGeneralK2.Odd.rowGap_plucker_step_of_subdiag_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:59.096334+00:00
-- url     : https://prove2.me/submissions/f78d139b-cc5d-440f-beaa-84c3d7a57ea4

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_d6.hex_95.Thm_ColomboGeneralK2_Odd_support_mem_of_entry_pos
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_ea.hex_db.Thm_ColomboGeneralK2_Odd_common_gap_cols_eq
import Theorems.hex_a8.hex_f0.Thm_ColomboGeneralK2_Odd_smallJOne_gap_cols_eq
import Theorems.hex_43.hex_bc.Thm_ColomboGeneralK2_Odd_smallJLast_gap_cols_eq
import Theorems.hex_93.hex_34.Thm_ColomboGeneralK2_Odd_rowGap_plucker_step
import Theorems.hex_c1.hex_ae.Thm_ColomboGeneralK2_Odd_bigRowGap_diagonalSupported
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
namespace ColomboGeneralK2.Odd
theorem _root_.solution
    {r c n : Nat} {A : Matrix (Fin r) (Fin c) ℝ}
    (S : MonotoneColumnIntervalSupport A)
    (rows : Fin (n + 2) ↪o Fin r) (cols : Fin (n + 2) ↪o Fin c)
    (hsupp : DiagonalSupported S rows cols)
    (hsub : ∀ t : Fin (n + 1),
      0 < A (rows t.succ) (cols t.castSucc))
    (i : Fin (n + 1))
    (hgap : (rows i.castSucc : Nat) + 1 < (rows i.succ : Nat))
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols)
    (hSame : ∀ (subRows : Fin (n + 2) ↪o Fin r),
      embeddingDispersion subRows < embeddingDispersion rows →
      DiagonalSupported S subRows cols →
        0 < matrixMinor A subRows cols) :
    0 < matrixMinor A rows cols := by
  have hD : DiagonalSupported S
      ((OddPlucker.commonColEmb (gapSlot i)).comp
        (insertGapOrderEmb rows i hgap))
      ((OddPlucker.middleEmb n).comp cols) := by
    rw [common_gap_cols_eq rows i hgap]
    exact hsupp.comp (OddPlucker.middleEmb n)
  have hsmall : DiagonalSupported S
      ((OddPlucker.smallJOneEmb (gapSlot i) (by
        change (i : Nat) + 1 < n + 2
        omega)).comp (insertGapOrderEmb rows i hgap))
      ((OddPlucker.topEmb n).comp cols) := by
    rw [smallJOne_gap_cols_eq rows i hgap]
    exact hsupp.comp (OddPlucker.topEmb n)
  have hcrossSmall : DiagonalSupported S
      ((OddPlucker.smallJLastEmb (gapSlot i)).comp
        (insertGapOrderEmb rows i hgap))
      ((OddPlucker.topEmb n).comp cols) := by
    rw [smallJLast_gap_cols_eq rows i hgap]
    intro t
    apply support_mem_of_entry_pos S
    change 0 < A (rows t.succ) (cols t.castSucc)
    exact hsub t
  have hbig := bigRowGap_diagonalSupported S rows cols hsupp hsub i hgap
  have hden : DiagonalSupported S
      ((OddPlucker.interiorEmb n).comp (insertGapOrderEmb rows i hgap))
      ((OddPlucker.topEmb n).comp cols) := by
    have hrest := hbig.comp (OddPlucker.topEmb n)
    convert hrest using 1
    ext t
    rfl
  exact rowGap_plucker_step S rows cols i hgap hD hden hsmall hbig
    hcrossSmall hLower hSame
end ColomboGeneralK2.Odd
