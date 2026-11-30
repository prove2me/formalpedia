-- Prove2me | solution 1 for PalomarQseriesPrimeCoefficients.geometric_iota_eq_of_sameIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:39:56.903175+00:00
-- url     : https://prove2.me/submissions/ba96f345-d862-4d34-93c0-a6b3e7010b35

import Definitions.hex_fa.hex_35.Def_PalomarQseriesPrimeCoefficients_Public
import Definitions.hex_a4.hex_b2.Def_PalomarQseriesPrimeCoefficients
import Definitions.hex_9a.hex_53.Def_PalomarQseriesPrimeCoefficients_Solution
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
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_bc.hex_6d.Thm_QseriesFormalization_Ch10_detPhi_neg_right
import Theorems.hex_13.hex_40.Thm_QseriesFormalization_Ch10_epsUnit_inv_val
import Theorems.hex_51.hex_16.Thm_QseriesFormalization_Ch10_epsUnit_val
import Theorems.hex_14.hex_cb.Thm_QseriesFormalization_Ch10_geometric_iota_eq_of_sameIdeal
import Theorems.hex_ef.hex_3c.Thm_QseriesFormalization_Ch10_negOnePowInt_even
import Theorems.hex_7b.hex_82.Thm_QseriesFormalization_Ch10_negOnePowInt_odd
import Theorems.hex_b6.hex_dc.Thm_QseriesFormalization_Ch10_norm_epsInvNatMul
import Theorems.hex_3a.hex_b7.Thm_QseriesFormalization_Ch10_norm_epsNatMul
import Theorems.hex_47.hex_d9.Thm_QseriesFormalization_Ch10_norm_epsZPowMul
import Theorems.hex_fe.hex_bd.Thm_QseriesFormalization_Ch10_reflectedSectorCert_delta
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
attribute [local simp] QseriesFormalization.Ch10.detPhi_neg_right
attribute [local simp] QseriesFormalization.Ch10.epsUnit_inv_val
attribute [local simp] QseriesFormalization.Ch10.epsUnit_val
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_even
attribute [local simp] QseriesFormalization.Ch10.negOnePowInt_odd
attribute [local simp] QseriesFormalization.Ch10.norm_epsInvNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsNatMul
attribute [local simp] QseriesFormalization.Ch10.norm_epsZPowMul
attribute [local simp] QseriesFormalization.Ch10.reflectedSectorCert_delta


section
namespace PalomarQseriesPrimeCoefficients
noncomputable section
private theorem norm_eq_internal (x : PhiInt) :
    PhiInt.norm x = QseriesFormalization.Ch10.PhiInt.norm (toInternalPhi x) := by
  rfl
private theorem neg_eq_internal (x : PhiInt) :
    toInternalPhi (-x) = -(toInternalPhi x) := by
  rfl
private theorem iotaCert_eq_internal {x : PhiInt}
    (c : GeometricSectorCert x) :
    iotaCert x c.toSectorCert =
      QseriesFormalization.Ch10.iotaCert (toInternalPhi x)
        (toInternalGeometric c).toSectorCert := by
  rfl
private theorem sameIdeal_to_internal {x y : PhiInt}
    (hxy : sameIdeal x y) :
    QseriesFormalization.Ch10.sameIdeal (toInternalPhi x) (toInternalPhi y) := by
  rcases hxy with ⟨m, negative, hxy⟩
  refine ⟨m, negative, ?_⟩
  cases negative with
  | false =>
      have h := congrArg toInternalPhi hxy
      simpa only [epsZPowMul_eq_internal] using h
  | true =>
      have h := congrArg toInternalPhi hxy
      simpa only [neg_eq_internal, epsZPowMul_eq_internal] using h
end
end PalomarQseriesPrimeCoefficients
end

set_option autoImplicit true
open PalomarQseriesPrimeCoefficients
noncomputable section
namespace PalomarQseriesPrimeCoefficients
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x y : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (hxy : sameIdeal x y)
    (c : GeometricSectorCert x) (d : GeometricSectorCert y) :
    iotaCert y d.toSectorCert = iotaCert x c.toSectorCert := by
  have hnormInternal :
      QseriesFormalization.Ch10.PhiInt.norm (toInternalPhi x) =
        -(p : Int) := by
    simpa only [← norm_eq_internal] using hnorm
  have h := QseriesFormalization.Ch10.geometric_iota_eq_of_sameIdeal
    hp hp10 hnormInternal (sameIdeal_to_internal hxy)
      (toInternalGeometric c) (toInternalGeometric d)
  simpa only [iotaCert_eq_internal] using h
end PalomarQseriesPrimeCoefficients
