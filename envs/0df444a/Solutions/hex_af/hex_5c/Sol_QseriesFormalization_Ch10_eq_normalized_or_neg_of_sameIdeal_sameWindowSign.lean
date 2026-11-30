-- Prove2me | solution 1 for QseriesFormalization.Ch10.eq_normalized_or_neg_of_sameIdeal_sameWindowSign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:57:07.100211+00:00
-- url     : https://prove2.me/submissions/b1f86729-0ef8-4f06-89c0-1fcb4c206224

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Theorems.hex_45.hex_ca.Thm_QseriesFormalization_Ch10_GeometricSectorCert_reflected_lift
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
import Theorems.hex_3b.hex_4e.Thm_QseriesFormalization_Ch10_PrimeFinAtom_kr_packConeAtom
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_af.hex_e3.Thm_QseriesFormalization_Ch10_epsZPowMul_add
import Theorems.hex_de.hex_02.Thm_QseriesFormalization_Ch10_epsZPowMul_opposite_of_ne_zero
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_dc.hex_8c.Thm_QseriesFormalization_Ch10_oppositeWindowSign_neg
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
import Theorems.hex_8c.hex_2a.Thm_QseriesFormalization_Ch10_sameWindowSign_not_opposite
attribute [local simp] QseriesFormalization.Ch10.GeometricSectorCert.reflected_lift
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
attribute [local simp] QseriesFormalization.Ch10.PrimeFinAtom.kr_packConeAtom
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
    {x y : PhiInt} (c : GeometricSectorCert x)
    (hy : SameWindowSign y) (hxy : sameIdeal x y) :
    y = epsZPowMul (-c.lift) x ∨
      y = -(epsZPowMul (-c.lift) x) := by
  rcases hxy with ⟨m, negative, hrel⟩
  by_cases hm : m = -c.lift
  · cases negative with
    | false => exact Or.inl (by simpa [hm] using hrel)
    | true => exact Or.inr (by simpa [hm] using hrel)
  · have hnonzero : m + c.lift ≠ 0 := by omega
    have hop := epsZPowMul_opposite_of_ne_zero hnonzero c.normalized
    have heq :
        epsZPowMul (m + c.lift) (epsZPowMul (-c.lift) x) =
          epsZPowMul m x := by
      calc
        epsZPowMul (m + c.lift) (epsZPowMul (-c.lift) x) =
            epsZPowMul ((m + c.lift) + (-c.lift)) x := by
              exact (epsZPowMul_add (m + c.lift) (-c.lift) x).symm
        _ = epsZPowMul m x := by congr 1; ring
    rw [heq] at hop
    cases negative with
    | false =>
        have hopy : OppositeWindowSign y := by
          change y = epsZPowMul m x at hrel
          rw [hrel]
          exact hop
        exact (sameWindowSign_not_opposite hy hopy).elim
    | true =>
        have hneg := oppositeWindowSign_neg hop
        have hopy : OppositeWindowSign y := by
          change y = -(epsZPowMul m x) at hrel
          rw [hrel]
          exact hneg
        exact (sameWindowSign_not_opposite hy hopy).elim
end QseriesFormalization.Ch10
