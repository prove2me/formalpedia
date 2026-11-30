-- Prove2me | solution 1 for QseriesFormalization.Ch10.exists_splitPrimeGenerator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:23:13.210615+00:00
-- url     : https://prove2.me/submissions/56ce6f17-5eee-463f-b856-f1023c469b83

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Theorems.hex_4a.hex_ee.Thm_QseriesFormalization_Ch10_five_isSquare_zmod_of_prime_mod10_one
import Theorems.hex_c7.hex_3f.Thm_QseriesFormalization_Ch10_exists_shortKernelVector
import Theorems.hex_04.hex_37.Thm_QseriesFormalization_Ch10_prime_dvd_normForm_of_shortKernelVector
import Theorems.hex_28.hex_5b.Thm_QseriesFormalization_Ch10_normForm_ne_zero_of_shortKernelVector
import Theorems.hex_4c.hex_ba.Thm_QseriesFormalization_Ch10_abs_normForm_lt_two_mul_of_shortKernelVector
import Theorems.hex_92.hex_5a.Thm_QseriesFormalization_Ch10_eq_pos_or_neg_of_dvd_abs_lt_two_mul
import Theorems.hex_5b.hex_20.Thm_QseriesFormalization_Ch10_PhiInt_add_a
import Theorems.hex_6d.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_add_b
import Theorems.hex_7c.hex_8e.Thm_QseriesFormalization_Ch10_PhiInt_mk_a
import Theorems.hex_8e.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_mk_b
import Theorems.hex_63.hex_1f.Thm_QseriesFormalization_Ch10_PhiInt_mul_a
import Theorems.hex_06.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_mul_b
import Theorems.hex_e5.hex_39.Thm_QseriesFormalization_Ch10_PhiInt_neg_a
import Theorems.hex_e7.hex_ca.Thm_QseriesFormalization_Ch10_PhiInt_neg_b
import Theorems.hex_5f.hex_ea.Thm_QseriesFormalization_Ch10_PhiInt_one_a
import Theorems.hex_e8.hex_18.Thm_QseriesFormalization_Ch10_PhiInt_one_b
import Theorems.hex_d1.hex_d2.Thm_QseriesFormalization_Ch10_PhiInt_sub_a
import Theorems.hex_c0.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_sub_b
import Theorems.hex_43.hex_17.Thm_QseriesFormalization_Ch10_PhiInt_zero_a
import Theorems.hex_df.hex_74.Thm_QseriesFormalization_Ch10_PhiInt_zero_b
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_b
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta



set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution {p : Nat}
    (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    ∃ π : PhiInt,
      PhiInt.norm π = (p : Int) ∨ PhiInt.norm π = -(p : Int) := by
  rcases five_isSquare_zmod_of_prime_mod10_one hp hp10 with ⟨t, ht⟩
  rcases exists_shortKernelVector p t hp.pos with ⟨v⟩
  let π : PhiInt := ⟨v.x, v.y⟩
  refine ⟨π, ?_⟩
  have hdiv := prime_dvd_normForm_of_shortKernelVector hp hp10
    (by simpa [pow_two] using ht) v
  have hne := normForm_ne_zero_of_shortKernelVector v
  have hlt := abs_normForm_lt_two_mul_of_shortKernelVector hp.pos v
  simpa [π, PhiInt.norm] using
    eq_pos_or_neg_of_dvd_abs_lt_two_mul hp.pos hdiv hne hlt
end QseriesFormalization.Ch10
