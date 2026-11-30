-- Prove2me | solution 1 for MulPowEq.Bridge.CrisLoc.MulPowEqLemmas.exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:54:53.566506+00:00
-- url     : https://prove2.me/submissions/7872780f-86b5-43b4-bb96-9aea13ebcaaa

import Mathlib
import Definitions.hex_89.hex_85.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_UniformContinuousConstSMulOfIsIsometricSMul
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_45.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRham
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_74.hex_a0.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Embedding
import Definitions.hex_f1.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_PadicField
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Definitions.hex_c6.hex_b8.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_MapEqPadicPowCyclotomicCharacter
import Definitions.hex_a4.hex_54.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_TruncLogEqOfPowEqZero
import Definitions.hex_8f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Period
import Definitions.hex_b9.hex_95.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrystallineLogarithm_ExistsPowDivFactorial
import Theorems.hex_ff.hex_94.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_mem_jac_of_pow
import Theorems.hex_37.hex_46.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_isUnit_of_sub_one_mem
import Theorems.hex_3d.hex_59.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_geom_sum_frob
import Theorems.hex_86.hex_54.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_p_mem_jac
import Theorems.hex_6b.hex_e9.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_mem_jac_of_theta
import Theorems.hex_ab.hex_9b.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_exists_pow_eq_mul
import Theorems.hex_09.hex_5f.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_theta_teich_sub_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_e7.hex_8f.Thm_Reformulated_AutPerF_Ainf_theta_omega
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_ef.hex_ee.Thm_Reformulated_AutPerF_tateRoot_pow
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MulPowEq
open Ideal Reformulated.AutPerF
open scoped Nat
open MulPowEq.Bridge MulPowEq.Bridge.CrisLoc MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
theorem _root_.solution [IsDomain R] {ε : tateModule p R} (hε : IsPrimitive ε) :
    ∃ w : Acris p R, IsUnit w ∧
      ∑ i ∈ Finset.range p, algebraMap (Ainf p R) (Acris p R) (Ainf.teich p ε.1) ^ i = p * w := by
  have hp : p.Prime := Fact.out
  set v := algebraMap (Ainf p R) (Acris p R) (Ainf.teich p (tateRoot ε)) with hv
  have h1 : algebraMap (Ainf p R) (Acris p R) (Ainf.teich p ε.1) = v ^ p := by
    rw [hv, ← map_pow, ← map_pow, tateRoot_pow]
  obtain ⟨g, hg⟩ := geom_sum_frob p v
  obtain ⟨c, hc, hc'⟩ := exists_pow_eq_mul _ (Ainf.theta_omega hε)
  have h2 : algebraMap (Ainf p R) (Acris p R) (Ainf.omega ε) = ∑ i ∈ Finset.range p, v ^ i := by
    simp [Ainf.omega, hv]
  have h3 : v - 1 ∈ jacobson (⊥ : Ideal (Acris p R)) := by
    have h4 := mem_jac_of_theta _ (theta_teich_sub_one ε)
    rw [map_sub, map_one, h1] at h4
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (v - 1) 1
    refine mem_jac_of_pow (n := p) ?_
    have : (v - 1) ^ p = (v ^ p - 1) - p * ((v - 1) * r) := by
      rw [sub_add_cancel, one_pow] at hr
      linear_combination -hr
    rw [this]
    exact sub_mem h4 (mul_mem_right _ _ p_mem_jac)
  refine ⟨c + (1 - p ^ (p - 1) + (v - 1) * g), isUnit_of_sub_one_mem ?_, ?_⟩
  · have : c + (1 - p ^ (p - 1) + (v - 1) * g) - 1 = c - p ^ (p - 1) + (v - 1) * g := by ring
    rw [this]
    refine add_mem (sub_mem hc ?_) (mul_mem_right _ _ h3)
    exact Ideal.pow_mem_of_mem _ p_mem_jac _ (by have := hp.two_le; omega)
  · rw [h1, hg, ← h2, hc']
    ring
end MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
