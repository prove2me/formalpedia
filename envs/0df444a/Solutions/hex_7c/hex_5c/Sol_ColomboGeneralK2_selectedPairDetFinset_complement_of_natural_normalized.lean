-- Prove2me | solution 1 for ColomboGeneralK2.selectedPairDetFinset_complement_of_natural_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:19:22.51283+00:00
-- url     : https://prove2.me/submissions/d00fab1d-a506-44eb-8ccf-0ab3a3cc6d41

import Definitions.hex_d8.hex_42.Def_ColomboGeneralK2_MatrixAdapter
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Theorems.hex_f9.hex_21.Thm_ColomboGeneralK2_normalized_complementary_minor
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_19.hex_09.Thm_ColomboGeneralK2_naturalReindexedX_selected_left
import Theorems.hex_a2.hex_26.Thm_ColomboGeneralK2_naturalReindexedY_selected_right
import Theorems.hex_84.hex_2c.Thm_ColomboGeneralK2_fin_compl_card_eq_two
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_56.hex_6d.Thm_ColomboGeneralK2_selectedPairDetFinset_eq
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign

set_option autoImplicit true
open ColomboGeneralK2
namespace ColomboGeneralK2
theorem _root_.solution
    {R : Type*} [CommRing R] {m : Nat}
    (X : Fin (m + 2) → Fin (2 * m) → Fin 2 → R)
    (Y : Fin (m + 2) → Fin 4 → Fin 2 → R)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R)
    (C : Matrix (Fin 4) (Fin (2 * m)) R)
    (hX : naturalReindexedX X = A * normalizedTop C)
    (hY : naturalReindexedY Y = normalizedKernel C)
    (S : Finset (Fin (m + 2))) (hs : S.card = m) :
    selectedPairDetFinset X S =
      A.det * selectedPairDetFinset (m := 2) Y Sᶜ := by
  let hc : Sᶜ.card = 2 := fin_compl_card_eq_two S hs
  let e := naturalFinsetShuffle S hs hc
  have hXsel := naturalReindexedX_selected_left X S hs hc
  have hYsel := naturalReindexedY_selected_right Y S hs hc
  have hcomp := normalized_complementary_minor (R := R) C e
  have hesign : (Equiv.Perm.sign e : R) = 1 := by
    simp [e]
  rw [hesign, one_mul] at hcomp
  have hXmatrix : selectedPairMatrix X (sortedPairVectorOfCard S hs) =
      A * (normalizedTop C).submatrix id (e ∘ Sum.inl) := by
    rw [← hXsel, hX]
    ext i j
    rfl
  have hYmatrix : selectedPairMatrix Y (sortedPairVectorOfCard Sᶜ hc) =
      (normalizedKernel C).submatrix id (e ∘ Sum.inr) := by
    rw [← hYsel, hY]
  rw [selectedPairDetFinset_eq X S hs,
    selectedPairDetFinset_eq (m := 2) Y Sᶜ hc]
  simp only [selectedPairDet]
  rw [hXmatrix, hYmatrix, Matrix.det_mul, hcomp]
end ColomboGeneralK2
