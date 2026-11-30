-- Prove2me | solution 1 for ColomboGeneralK2.sum_tupleTerm_eq_factorial_mul_subset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:22:19.813026+00:00
-- url     : https://prove2.me/submissions/6e4d1397-16aa-4ad8-a33a-a798929d1293

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Definitions.hex_fb.hex_82.Def_ColomboGeneralK2_OddDeBruijnFinite
import Theorems.hex_dc.hex_d3.Thm_ColomboGeneralK2_selectedPairMatrix_det_zero_of_not_injective
import Theorems.hex_37.hex_b0.Thm_ColomboGeneralK2_sum_tupleTerm_fiber
import Theorems.hex_d2.hex_db.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_ne
import Theorems.hex_af.hex_98.Thm_ColomboGeneralK2_antiDiagonalBlockMatrix_same
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_32.hex_5e.Thm_ColomboGeneralK2_finsetPairedShuffle_sign
import Theorems.hex_71.hex_1b.Thm_ColomboGeneralK2_naturalFinsetShuffle_sign
import Theorems.hex_3c.hex_2c.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_left
import Theorems.hex_66.hex_e3.Thm_ColomboGeneralK2_selectedComplementPairEquiv_apply_right
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_ne
attribute [local simp] ColomboGeneralK2.antiDiagonalBlockMatrix_same
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.finsetPairedShuffle_sign
attribute [local simp] ColomboGeneralK2.naturalFinsetShuffle_sign
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_left
attribute [local simp] ColomboGeneralK2.selectedComplementPairEquiv_apply_right
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2
theorem _root_.solution {m s : Nat}
    (Z : Fin s → Fin (2 * m) → Fin 2 → R) (w : Fin s → R) :
    (∑ x : Fin m → Fin s, tupleTerm Z w x) =
      (m.factorial : R) *
        ∑ S ∈ (Finset.univ : Finset (Fin s)).powersetCard m,
          (∏ t ∈ S, w t) * selectedPairDetFinset Z S := by
  classical
  have hzero : ∀ x : Fin m → Fin s, ¬ Function.Injective x → tupleTerm Z w x = 0 := by
    intro x hx
    unfold tupleTerm
    rw [selectedPairMatrix_det_zero_of_not_injective Z x hx]
    simp
  have hinjective : (∑ x : Fin m → Fin s, tupleTerm Z w x) =
      ∑ x : InjectiveTuple m s, tupleTerm Z w x.1 := by
    calc
      _ = ∑ x ∈ (Finset.univ : Finset (Fin m → Fin s)) with Function.Injective x,
          tupleTerm Z w x := by
        symm
        apply Finset.sum_filter_of_ne
        intro x _ hx
        by_contra h
        exact hx (hzero x h)
      _ = _ := Finset.sum_subtype (p := Function.Injective)
        (Finset.univ.filter Function.Injective) (by intro x; simp) (tupleTerm Z w)
  rw [hinjective]
  calc
    _ = ∑ S : LabelSet m s,
        ∑ x ∈ (Finset.univ : Finset (InjectiveTuple m s)) with tupleImage x = S,
          tupleTerm Z w x.1 := by
      exact (Finset.sum_fiberwise Finset.univ tupleImage (fun x ↦ tupleTerm Z w x.1)).symm
    _ = ∑ S : LabelSet m s,
        ∑ x : {x : InjectiveTuple m s // tupleImage x = S}, tupleTerm Z w x.1 := by
      apply Finset.sum_congr rfl
      intro S _
      exact Finset.sum_subtype (p := fun x : InjectiveTuple m s ↦ tupleImage x = S)
        (Finset.univ.filter fun x : InjectiveTuple m s ↦ tupleImage x = S)
        (by intro x; simp) (fun x ↦ tupleTerm Z w x.1)
    _ = ∑ S : LabelSet m s,
        (m.factorial : R) *
          ((∏ t ∈ S.1, w t) * selectedPairDetFinset Z S.1) := by
      apply Finset.sum_congr rfl
      intro S _
      exact sum_tupleTerm_fiber Z w S
    _ = ∑ S ∈ (Finset.univ : Finset (Fin s)).powersetCard m,
        (m.factorial : R) * ((∏ t ∈ S, w t) * selectedPairDetFinset Z S) := by
      symm
      exact Finset.sum_subtype _ (by simp) (fun S ↦
        (m.factorial : R) * ((∏ t ∈ S, w t) * selectedPairDetFinset Z S))
    _ = _ := by rw [Finset.mul_sum]
end ColomboGeneralK2
