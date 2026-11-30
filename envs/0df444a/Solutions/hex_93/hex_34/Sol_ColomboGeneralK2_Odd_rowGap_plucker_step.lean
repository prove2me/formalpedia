-- Prove2me | solution 1 for ColomboGeneralK2.Odd.rowGap_plucker_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:23.542298+00:00
-- url     : https://prove2.me/submissions/ec148728-ef2d-4184-8d17-07a54af504e7

import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_7a.hex_a8.Thm_ColomboGeneralK2_Odd_dropFirst_insertGap_dispersion_lt
import Theorems.hex_b0.hex_95.Thm_ColomboGeneralK2_Odd_dropLast_insertGap_dispersion_lt
import Theorems.hex_df.hex_f1.Thm_ColomboGeneralK2_Odd_natural_plucker_target_pos
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_84.hex_36.Thm_ColomboGeneralK2_OddPlucker_natural_plucker_target_pos
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_2e.hex_f1.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_erase
import Theorems.hex_a2.hex_69.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_zero_of_not_diagonalSupported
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
    (i : Fin (n + 1))
    (hgap : (rows i.castSucc : Nat) + 1 < (rows i.succ : Nat))
    (hDsup : DiagonalSupported S
      ((OddPlucker.commonColEmb (gapSlot i)).comp
        (insertGapOrderEmb rows i hgap))
      ((OddPlucker.middleEmb n).comp cols))
    (hdenSup : DiagonalSupported S
      ((OddPlucker.interiorEmb n).comp
        (insertGapOrderEmb rows i hgap))
      ((OddPlucker.topEmb n).comp cols))
    (hsmallSup : DiagonalSupported S
      ((OddPlucker.smallJOneEmb (gapSlot i) (by
        change (i : Nat) + 1 < n + 2
        omega)).comp (insertGapOrderEmb rows i hgap))
      ((OddPlucker.topEmb n).comp cols))
    (hbigSup : DiagonalSupported S
      ((Fin.succOrderEmb (n + 2)).comp
        (insertGapOrderEmb rows i hgap)) cols)
    (hcrossSmallSup : DiagonalSupported S
      ((OddPlucker.smallJLastEmb (gapSlot i)).comp
        (insertGapOrderEmb rows i hgap))
      ((OddPlucker.topEmb n).comp cols))
    (hLower : ∀ l : Nat, l < n + 2 →
      ∀ (subRows : Fin l ↪o Fin r) (subCols : Fin l ↪o Fin c),
        DiagonalSupported S subRows subCols →
          0 < matrixMinor A subRows subCols)
    (hSame : ∀ (subRows : Fin (n + 2) ↪o Fin r),
      embeddingDispersion subRows < embeddingDispersion rows →
      DiagonalSupported S subRows cols →
        0 < matrixMinor A subRows cols) :
    0 < matrixMinor A rows cols := by
  let p : Fin (n + 3) := gapSlot i
  let full : Fin (n + 3) ↪o Fin r := insertGapOrderEmb rows i hgap
  let X : Matrix (Fin (n + 2)) (Fin (n + 3)) ℝ :=
    (A.submatrix full cols).transpose
  have hp0 : (0 : Fin (n + 3)) < p := by
    change 0 < (i : Nat) + 1
    omega
  have hpLast : p < Fin.last (n + 2) := by
    change (i : Nat) + 1 < n + 2
    omega
  have hDpos : 0 < (X.submatrix (OddPlucker.middleEmb n)
      (OddPlucker.commonColEmb p)).det := by
    have hpos := hLower n (by omega)
      ((OddPlucker.commonColEmb p).comp full)
      ((OddPlucker.middleEmb n).comp cols) hDsup
    rw [matrixMinor] at hpos
    rw [← Matrix.det_transpose] at hpos
    simpa [X, Matrix.submatrix_submatrix] using hpos
  have hden : 0 < OddPlucker.denMinor X := by
    have hpos := hLower (n + 1) (by omega)
      ((OddPlucker.interiorEmb n).comp full)
      ((OddPlucker.topEmb n).comp cols) hdenSup
    rw [matrixMinor] at hpos
    rw [← Matrix.det_transpose] at hpos
    simpa [OddPlucker.denMinor, X, Matrix.submatrix_submatrix] using hpos
  have hsmall : 0 < OddPlucker.smallJOneMinor X p hpLast := by
    have hpos := hLower (n + 1) (by omega)
      ((OddPlucker.smallJOneEmb p hpLast).comp full)
      ((OddPlucker.topEmb n).comp cols) hsmallSup
    rw [matrixMinor] at hpos
    rw [← Matrix.det_transpose] at hpos
    simpa [OddPlucker.smallJOneMinor, X, Matrix.submatrix_submatrix] using hpos
  have hbig : 0 < OddPlucker.bigPJLastMinor X := by
    let bigRows := (Fin.succOrderEmb (n + 2)).comp full
    have hpos := hSame bigRows
      (by simpa [bigRows, full] using
        dropFirst_insertGap_dispersion_lt rows i hgap) hbigSup
    rw [matrixMinor] at hpos
    rw [← Matrix.det_transpose] at hpos
    simpa [OddPlucker.bigPJLastMinor, X, bigRows,
      Matrix.submatrix_submatrix] using hpos
  have hcrossSmall : 0 ≤ OddPlucker.smallJLastMinor X p := by
    have hpos := hLower (n + 1) (by omega)
      ((OddPlucker.smallJLastEmb p).comp full)
      ((OddPlucker.topEmb n).comp cols) hcrossSmallSup
    rw [matrixMinor] at hpos
    rw [← Matrix.det_transpose] at hpos
    simpa [OddPlucker.smallJLastMinor, X,
      Matrix.submatrix_submatrix] using hpos.le
  have hcrossBig : 0 ≤ OddPlucker.bigJOnePMinor X := by
    let crossRows : Fin (n + 2) ↪o Fin r :=
      (Fin.castAddOrderEmb 1).comp full
    by_cases hs : DiagonalSupported S crossRows cols
    · have hpos : 0 < matrixMinor A crossRows cols :=
        hSame crossRows (by
          simpa [crossRows, full] using
            dropLast_insertGap_dispersion_lt rows i hgap) hs
      rw [matrixMinor] at hpos
      rw [← Matrix.det_transpose] at hpos
      have hpre : (⇑(OddPlucker.prefixEmb n) : Fin (n + 2) → Fin (n + 3)) =
          ⇑(Fin.castAddOrderEmb 1) := by
        funext t; rfl
      simpa [OddPlucker.bigJOnePMinor, X, crossRows,
        Matrix.submatrix_submatrix, hpre] using hpos.le
    · have hz := matrixMinor_eq_zero_of_not_diagonalSupported S crossRows cols hs
      rw [matrixMinor] at hz
      rw [← Matrix.det_transpose] at hz
      change 0 ≤ (X.submatrix id (OddPlucker.prefixEmb n)).det
      change 0 ≤ (A.submatrix
        ((OddPlucker.prefixEmb n).comp full) cols).transpose.det
      have heq : (OddPlucker.prefixEmb n).comp full = crossRows := by rfl
      rw [heq, hz]
  have htarget : 0 < OddPlucker.targetMinor X p :=
    OddPlucker.natural_plucker_target_pos X p hp0 hpLast hDpos.ne'
      hden hsmall hbig hcrossSmall hcrossBig
  change 0 < ((A.submatrix full cols).transpose.submatrix id
    (gapSlot i).succAboveOrderEmb).det at htarget
  rw [← Matrix.det_transpose] at htarget
  change 0 < matrixMinor A ((gapSlot i).succAboveOrderEmb.comp full) cols at htarget
  rw [show (gapSlot i).succAboveOrderEmb.comp full = rows by
    simpa [full] using insertGapOrderEmb_erase rows i hgap] at htarget
  exact htarget
end ColomboGeneralK2.Odd
