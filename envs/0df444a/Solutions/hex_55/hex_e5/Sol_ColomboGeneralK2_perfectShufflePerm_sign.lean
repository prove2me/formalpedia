-- Prove2me | solution 1 for ColomboGeneralK2.perfectShufflePerm_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:28:50.431073+00:00
-- url     : https://prove2.me/submissions/451f5fcf-ccfe-48ff-af3c-0927acfd5cd5

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
import Theorems.hex_ec.hex_eb.Thm_ColomboGeneralK2_sumSideEquiv_inl
import Theorems.hex_9b.hex_41.Thm_ColomboGeneralK2_sumSideEquiv_inr
import Theorems.hex_76.hex_79.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_left
import Theorems.hex_72.hex_10.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_right
import Theorems.hex_a5.hex_86.Thm_ColomboGeneralK2_pairColumnEquiv_left_val
import Theorems.hex_9c.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_right_val
import Theorems.hex_ce.hex_a2.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_left
import Theorems.hex_bf.hex_bd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_right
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
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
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
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply


attribute [local simp] ColomboGeneralK2.sumSideEquiv_inl
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inr
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_left
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_right
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_left_val
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_right_val
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_left
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_right
section
namespace ColomboGeneralK2
open scoped BigOperators
noncomputable section
@[simp]
private theorem finSumFinEquiv_symm_apply_addNat_self (m : Nat) (q : Fin m) :
    (@finSumFinEquiv m m).symm (q.addNat m) = Sum.inr q := by
  rw [show q.addNat m = Fin.natAdd m q by
    ext
    simp [Nat.add_comm]]
  exact finSumFinEquiv_symm_apply_natAdd q
end
end ColomboGeneralK2
end

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2
theorem _root_.solution (m : Nat) :
    Equiv.Perm.sign (perfectShufflePerm m) = (-1 : ℤˣ) ^ (m.choose 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  simp_rw [← (groupedPairColumnEquiv m).prod_comp,
    ← Finset.prod_map_equiv (groupedPairColumnEquiv m).symm]
  simp only [Equiv.symm_symm, ← Fin.val_fin_lt, Function.comp_apply,
    ← Finset.prod_ite_mem_eq (Finset.map _ _), Finset.mem_map_equiv,
    Finset.mem_Ioi, Fintype.prod_sum_type,
    perfectShufflePerm_grouped_left, perfectShufflePerm_grouped_right,
    groupedPairColumnEquiv_left_val, groupedPairColumnEquiv_right_val,
    pairColumnEquiv_left_val, pairColumnEquiv_right_val]
  have hleftRight (x y : Fin m) : (x : Nat) < (y : Nat) + m := by omega
  have hevenOdd (x y : Fin m) :
      2 * (x : Nat) < 2 * (y : Nat) + 1 ↔ x ≤ y := by omega
  have hdouble (x y : Fin m) :
      2 * (x : Nat) < 2 * (y : Nat) ↔ x < y := by omega
  have hodd (x y : Fin m) :
      2 * (x : Nat) + 1 < 2 * (y : Nat) + 1 ↔ x < y := by omega
  have hadd (x y : Fin m) :
      (x : Nat) + m < (y : Nat) + m ↔ x < y := by omega
  have hrightLeft (x y : Fin m) : ¬((x : Nat) + m < (y : Nat)) := by omega
  simp only [hleftRight, if_true, hevenOdd, hrightLeft, if_false]
  simp only [hdouble, hodd, hadd]
  have hsame (p : Prop) [Decidable p] :
      (if p then (if p then (1 : ℤˣ) else -1) else 1) = 1 := by
    simp
  simp only [Fin.val_fin_lt, hsame, Finset.prod_const_one, mul_one, one_mul]
  have hinner (x : Fin m) :
      (∏ y : Fin m, if x ≤ y then (1 : ℤˣ) else -1) = (-1) ^ (x : Nat) := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, one_mul]
    rw [show {y ∈ (Finset.univ : Finset (Fin m)) | ¬x ≤ y} = Finset.Iio x by
      ext y
      simp]
    rw [Fin.card_Iio]
  simp_rw [hinner]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  calc
    ∑ i : Fin m, (i : Nat) = ∑ i ∈ Finset.range m, i := by
      simpa using Fin.sum_univ_eq_sum_range id m
    _ = m * (m - 1) / 2 := Finset.sum_range_id m
    _ = m.choose 2 := (Nat.choose_two_right m).symm
end ColomboGeneralK2
