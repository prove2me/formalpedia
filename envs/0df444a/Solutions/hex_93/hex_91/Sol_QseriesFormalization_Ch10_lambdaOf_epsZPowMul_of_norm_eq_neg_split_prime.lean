-- Prove2me | solution 1 for QseriesFormalization.Ch10.lambdaOf_epsZPowMul_of_norm_eq_neg_split_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:05:06.738335+00:00
-- url     : https://prove2.me/submissions/2a9cb910-f54c-45f6-aac8-27b554e08e97

import Definitions.hex_1c.hex_2c.Def_QseriesFormalization_Ch10_SectorNormalization
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Mathlib.Tactic
import Definitions.hex_9d.hex_cc.Def_QseriesFormalization_Ch10_LNormalization
import Theorems.hex_a6.hex_1f.Thm_QseriesFormalization_Ch10_lambdaOf_epsInvMul_of_norm_eq_neg_split_prime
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
import Theorems.hex_e6.hex_10.Thm_QseriesFormalization_Ch10_epsMul_eq_mul
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_ec.hex_42.Thm_QseriesFormalization_Ch10_lambdaOf_eps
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
private theorem lambdaOf_epsNatMul_of_norm_eq_neg_split_prime
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int)) :
    ∀ n : Nat,
      lambdaOf (epsNatMul n x) = lambdaOf x + (n : ZMod 3) := by
  intro n
  induction n with
  | zero => simp [epsNatMul]
  | succ n ih =>
      have hiternorm : PhiInt.norm (epsNatMul n x) = -(p : Int) := by
        rw [norm_epsNatMul, hnorm]
      have hiter2 : toF4 (epsNatMul n x) ≠ (0, 0) :=
        split_prime_mod2_nonzero hp hp10 (Or.inr hiternorm)
      rw [epsNatMul, epsMul_eq_mul, lambdaOf_eps _ hiter2, ih]
      push_cast
      ring
private theorem lambdaOf_epsInvNatMul_of_norm_eq_neg_split_prime
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int)) :
    ∀ n : Nat,
      lambdaOf (epsInvNatMul n x) = lambdaOf x - (n : ZMod 3) := by
  intro n
  induction n with
  | zero => simp [epsInvNatMul]
  | succ n ih =>
      have hiternorm : PhiInt.norm (epsInvNatMul n x) = -(p : Int) := by
        rw [norm_epsInvNatMul, hnorm]
      rw [epsInvNatMul,
        lambdaOf_epsInvMul_of_norm_eq_neg_split_prime hp hp10 hiternorm, ih]
      push_cast
      ring
end Ch10
end QseriesFormalization
end

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int)) (m : Int) :
    lambdaOf (epsZPowMul m x) = lambdaOf x + (m : ZMod 3) := by
  cases m with
  | ofNat n =>
      simpa [epsZPowMul] using
        lambdaOf_epsNatMul_of_norm_eq_neg_split_prime hp hp10 hnorm n
  | negSucc n =>
      change lambdaOf (epsInvNatMul (n + 1) x) =
        lambdaOf x + ((Int.negSucc n : Int) : ZMod 3)
      rw [lambdaOf_epsInvNatMul_of_norm_eq_neg_split_prime hp hp10 hnorm]
      push_cast
      ring
end QseriesFormalization.Ch10
