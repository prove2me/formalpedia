-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsQuadraticEisensteinCuspGcd_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T01:56:51.066972+00:00
-- url     : https://prove2.me/submissions/87d99367-d46d-4b95-b36f-fd75b444ff11

import Definitions.hex_dc.hex_31.Def_QEC_Coding_ExpanderCodes_LPSModularDilation
import Definitions.hex_b1.hex_11.Def_QEC_Coding_ExpanderCodes_LPSCharacterEisensteinCusps
import Theorems.hex_e1.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsEisensteinCuspGcd_unit_reduce
import Theorems.hex_f3.hex_d5.Thm_QEC_Coding_TannerLiftedProduct_lpsIntGcd_prime_sq
import Theorems.hex_2e.hex_b9.Thm_QEC_Coding_TannerLiftedProduct_lpsPrimeCuspShift_unit
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution (q : ℕ) [Fact q.Prime]
    (γ : SL(2,ℤ)) (r : Fin q) (hr : r≠0) (D : ℤ) (hC : γ 1 0=(q:ℤ)*D) :
    Int.gcd ((q:ℤ)*γ 0 0+(r.val:ℤ)*γ 1 0) ((q:ℤ)*γ 1 0)=
      if (((γ 0 0+(r.val:ℤ)*D):ℤ):ZMod q)=0 then q^2 else q := by
  have hunit := lpsPrimeCuspShift_unit q r hr
  have hq : (q:ℤ)≠0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have he : (q:ℤ)*γ 0 0+(r.val:ℤ)*γ 1 0=(q:ℤ)*(γ 0 0+(r.val:ℤ)*D) := by
    rw [hC];ring
  have hd : (q:ℤ)∣(q:ℤ)*γ 0 0+(r.val:ℤ)*γ 1 0 := by
    rw [he];exact dvd_mul_right _ _
  have hd2 : (q:ℤ)^2∣(q:ℤ)*γ 0 0+(r.val:ℤ)*γ 1 0 ↔
      (((γ 0 0+(r.val:ℤ)*D):ℤ):ZMod q)=0 := by
    rw [he,pow_two,mul_dvd_mul_iff_left hq]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).symm
  rw [lpsEisensteinCuspGcd_unit_reduce (q:ℤ) γ r.val (by simpa using hunit),
    lpsIntGcd_prime_sq]
  by_cases hz : (((γ 0 0+(r.val:ℤ)*D):ℤ):ZMod q)=0
  · rw [if_pos (hd2.mpr hz),if_pos hz]
  · rw [if_neg (fun h => hz (hd2.mp h)),if_pos hd,if_neg hz]
end QEC.Coding.TannerLiftedProduct
