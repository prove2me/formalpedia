-- Prove2me | solution 1 for PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas.exists_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:26:25.686802+00:00
-- url     : https://prove2.me/submissions/8e35b472-140e-4d62-b63d-d4ca285b7c99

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
import Theorems.hex_49.hex_75.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_expand
import Theorems.hex_b1.hex_8d.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_p_mem
import Theorems.hex_55.hex_f3.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_mem_rad
import Theorems.hex_8d.hex_0b.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_pow_dvd_of_prod
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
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
open PowMulEqZero
open Ideal Reformulated.AutPerF
open scoped Nat
open PowMulEqZero.Bridge PowMulEqZero.Bridge.CrisLoc PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
theorem _root_.solution [IsDomain R] (e : Tilt p R) (he : PreTilt.untilt e = 1) :
    ∃ k : ℕ, (p : Acris p R) ^ (k + 1) ∣
      ((algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e) - 1) ^ (p - 1)) ^ k := by
  have hp : p.Prime := Fact.out
  obtain ⟨w, hw⟩ : ∃ w : Ainf p R, w ^ p = Ainf.teich p e :=
    ⟨Ainf.teich p ((frobeniusEquiv (Tilt p R) p).symm e), by
      rw [← map_pow, frobeniusEquiv_symm_pow_p]⟩
  have hg : (∑ i ∈ Finset.range p, w ^ i) * (w - 1) = Ainf.teich p e - 1 := by
    rw [geom_sum_mul, hw]
  have h0 : Ainf.theta p R (Ainf.teich p e - 1) = 0 := by
    rw [map_sub, Ainf.theta_teich, he, map_one, sub_self]
  have hm := mem_rad _ h0
  have hw1 : algebraMap (Ainf p R) (Acris p R) (w - 1) ∈ (span {(p : Acris p R)}).radical := by
    obtain ⟨h, hh⟩ := expand hp (w - 1)
    rw [sub_add_cancel, hw] at hh
    apply Ideal.mem_radical_of_pow_mem (m := p)
    have : (w - 1) ^ p = (Ainf.teich p e - 1) - p * ((w - 1) * (1 + (w - 1) * h)) := by
      linear_combination -hh
    rw [← map_pow, this, map_sub, map_mul, map_natCast]
    exact sub_mem hm (Ideal.mul_mem_right _ _ p_mem)
  have hs : algebraMap (Ainf p R) (Acris p R) (∑ i ∈ Finset.range p, w ^ i) ∈
      (span {(p : Acris p R)}).radical := by
    have : (∑ i ∈ Finset.range p, w ^ i) = p + ∑ i ∈ Finset.range p, (w ^ i - 1) := by
      simp [Finset.sum_sub_distrib]
    rw [this, map_add, map_natCast, map_sum]
    refine add_mem p_mem (Ideal.sum_mem _ fun i _ => ?_)
    obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one w i
    rw [hc, map_mul]
    exact Ideal.mul_mem_right _ _ hw1
  have hg' : algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e) - 1 =
      algebraMap (Ainf p R) (Acris p R) (∑ i ∈ Finset.range p, w ^ i) *
        algebraMap (Ainf p R) (Acris p R) (w - 1) := by
    rw [← map_mul, hg, map_sub, map_one]
  rw [← hg, map_mul] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · rw [hg']; exact pow_dvd_of_prod _ h hw1
  · rw [hg', mul_comm]; exact pow_dvd_of_prod _ h hs
end PowMulEqZero.Bridge.CrisLoc.PowMulEqZeroLemmas
