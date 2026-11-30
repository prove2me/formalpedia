-- Prove2me | solution 1 for QseriesFormalization.Ch10.lambdaOf_ne_one_iff_windowComp_mod2_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:57:36.697562+00:00
-- url     : https://prove2.me/submissions/5b6dc443-6243-4344-b545-0b3951be8f03

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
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


section
namespace QseriesFormalization
namespace Ch10
private theorem intCast_zmod2_eq_of_mod_eq (a b : Int)
    (h : a % 2 = b % 2) : (a : ZMod 2) = (b : ZMod 2) :=
  (ZMod.intCast_eq_intCast_iff' a b 2).2 h
end Ch10
end QseriesFormalization
end

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    (x : PhiInt) (hx : toF4 x ≠ (0, 0)) :
    lambdaOf x ≠ 1 ↔ windowComp x % 2 = 1 := by
  by_cases ha0 : x.a % 2 = 0
  · by_cases hb0 : x.b % 2 = 0
    · exfalso
      apply hx
      ext
      · simpa [toF4] using intCast_zmod2_eq_of_mod_eq x.a 0 ha0
      · simpa [toF4] using intCast_zmod2_eq_of_mod_eq x.b 0 hb0
    · have hb1 : x.b % 2 = 1 := by omega
      have haZ : (x.a : ZMod 2) = 0 := by
        simpa using intCast_zmod2_eq_of_mod_eq x.a 0 ha0
      have hbZ : (x.b : ZMod 2) = 1 := by
        simpa using intCast_zmod2_eq_of_mod_eq x.b 1 hb1
      have hlambda : lambdaOf x = 2 := by
        unfold lambdaOf toF4 discreteLog
        rw [haZ, hbZ]
        decide
      have hwindow : windowComp x % 2 = 1 := by
        simp only [windowComp]
        omega
      rw [hlambda, hwindow]
      decide
  · have ha1 : x.a % 2 = 1 := by omega
    by_cases hb0 : x.b % 2 = 0
    · have haZ : (x.a : ZMod 2) = 1 := by
        simpa using intCast_zmod2_eq_of_mod_eq x.a 1 ha1
      have hbZ : (x.b : ZMod 2) = 0 := by
        simpa using intCast_zmod2_eq_of_mod_eq x.b 0 hb0
      have hlambda : lambdaOf x = 0 := by
        unfold lambdaOf toF4 discreteLog
        rw [haZ, hbZ]
        decide
      have hwindow : windowComp x % 2 = 1 := by
        simp only [windowComp]
        omega
      rw [hlambda, hwindow]
      decide
    · have hb1 : x.b % 2 = 1 := by omega
      have haZ : (x.a : ZMod 2) = 1 := by
        simpa using intCast_zmod2_eq_of_mod_eq x.a 1 ha1
      have hbZ : (x.b : ZMod 2) = 1 := by
        simpa using intCast_zmod2_eq_of_mod_eq x.b 1 hb1
      have hlambda : lambdaOf x = 1 := by
        unfold lambdaOf toF4 discreteLog
        rw [haZ, hbZ]
        decide
      have hwindow : windowComp x % 2 = 0 := by
        simp only [windowComp]
        omega
      rw [hlambda, hwindow]
      decide
end QseriesFormalization.Ch10
