-- Prove2me | solution 1 for QseriesFormalization.Ch10.exists_sign_windowComp_zmod5_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:10:52.388372+00:00
-- url     : https://prove2.me/submissions/ee3ee16a-2ebf-44eb-b6fb-3cbb5f1e173d

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Theorems.hex_c4.hex_40.Thm_QseriesFormalization_Ch10_windowComp_sq_zmod5_eq_one_of_norm_eq_neg_split_prime
import Theorems.hex_5b.hex_20.Thm_QseriesFormalization_Ch10_PhiInt_add_a
import Theorems.hex_6d.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_add_b
import Theorems.hex_31.hex_58.Thm_QseriesFormalization_Ch10_PhiInt_intCast_a
import Theorems.hex_a4.hex_83.Thm_QseriesFormalization_Ch10_PhiInt_intCast_b
import Theorems.hex_7c.hex_8e.Thm_QseriesFormalization_Ch10_PhiInt_mk_a
import Theorems.hex_8e.hex_c9.Thm_QseriesFormalization_Ch10_PhiInt_mk_b
import Theorems.hex_63.hex_1f.Thm_QseriesFormalization_Ch10_PhiInt_mul_a
import Theorems.hex_06.hex_ed.Thm_QseriesFormalization_Ch10_PhiInt_mul_b
import Theorems.hex_e5.hex_39.Thm_QseriesFormalization_Ch10_PhiInt_neg_a
import Theorems.hex_e7.hex_ca.Thm_QseriesFormalization_Ch10_PhiInt_neg_b
import Theorems.hex_b7.hex_32.Thm_QseriesFormalization_Ch10_PhiInt_norm_phi
import Theorems.hex_5f.hex_ea.Thm_QseriesFormalization_Ch10_PhiInt_one_a
import Theorems.hex_e8.hex_18.Thm_QseriesFormalization_Ch10_PhiInt_one_b
import Theorems.hex_d1.hex_d2.Thm_QseriesFormalization_Ch10_PhiInt_sub_a
import Theorems.hex_c0.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_sub_b
import Theorems.hex_43.hex_17.Thm_QseriesFormalization_Ch10_PhiInt_zero_a
import Theorems.hex_df.hex_74.Thm_QseriesFormalization_Ch10_PhiInt_zero_b
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.add_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.intCast_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.intCast_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mk_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.mul_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.neg_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.norm_phi
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.one_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.sub_b
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_a
attribute [local simp] QseriesFormalization.Ch10.PhiInt.zero_b
attribute [local simp] QseriesFormalization.Ch10.epsUnit_inv_val
attribute [local simp] QseriesFormalization.Ch10.epsUnit_val
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.norm_epsInvNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsZPowMul
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta



set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp10 : p % 10 = 1) {x : PhiInt}
    (hnorm : PhiInt.norm x = -(p : Int)) :
    ∃ y : PhiInt, (y = x ∨ y = -x) ∧
      ((windowComp y : Int) : ZMod 5) = 1 := by
  letI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hsq :=
    windowComp_sq_zmod5_eq_one_of_norm_eq_neg_split_prime hp10 hnorm
  have hfac :
      (((windowComp x : Int) : ZMod 5) - 1) *
        (((windowComp x : Int) : ZMod 5) + 1) = 0 := by
    calc
      (((windowComp x : Int) : ZMod 5) - 1) *
          (((windowComp x : Int) : ZMod 5) + 1) =
          ((windowComp x : Int) : ZMod 5) ^ 2 - 1 := by ring
      _ = 0 := by rw [hsq]; ring
  rcases mul_eq_zero.mp hfac with hplus | hminus
  · refine ⟨x, Or.inl rfl, sub_eq_zero.mp hplus⟩
  · refine ⟨-x, Or.inr rfl, ?_⟩
    have hx : ((windowComp x : Int) : ZMod 5) = -1 := by
      calc
        ((windowComp x : Int) : ZMod 5) =
            (((windowComp x : Int) : ZMod 5) + 1) - 1 := by ring
        _ = -1 := by rw [hminus]; ring
    have hwindow_neg : windowComp (-x) = -windowComp x := by
      simp [windowComp]
      ring
    rw [hwindow_neg]
    push_cast
    rw [hx]
    norm_num
end QseriesFormalization.Ch10
