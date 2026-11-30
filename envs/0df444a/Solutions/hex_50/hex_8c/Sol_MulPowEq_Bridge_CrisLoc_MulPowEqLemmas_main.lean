-- Prove2me | solution 1 for MulPowEq.Bridge.CrisLoc.MulPowEqLemmas.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:16.723166+00:00
-- url     : https://prove2.me/submissions/a88aaf81-361a-4410-8cd9-a96cc762832d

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
import Theorems.hex_52.hex_7e.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_p_dvd_pow
import Theorems.hex_9c.hex_0c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_p_dvd_pow
import Theorems.hex_09.hex_5f.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_theta_teich_sub_one
import Theorems.hex_16.hex_92.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_logTeich_dvd_of_ne_one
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
open MulPowEq
open Ideal Reformulated.AutPerF
open scoped Nat
open MulPowEq.Bridge MulPowEq.Bridge.CrisLoc MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
theorem _root_.solution [IsDomain R] (η : tateModule p R) (hη : η ≠ 1) (b : Bcris p R) :
    ∃ (n : ℕ) (x : Acris p R), b * algebraMap (Acris p R) (Bcris p R)
      (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1 - 1)) ^ n =
      algebraMap (Acris p R) (Bcris p R) x := by
  set μ := algebraMap (Ainf p R) (Acris p R) (Ainf.teich p η.1 - 1) with hμ
  obtain ⟨⟨x, s, hs⟩, hb⟩ := IsLocalization.surj (BcrisPlus.periods p R) b
  have h1 : ∃ (n : ℕ) (y : Acris p R), algebraMap (Acris p R) (BcrisPlus p R) μ ^ n =
      s * algebraMap (Acris p R) (BcrisPlus p R) y := by
    clear hb
    induction hs using Submonoid.closure_induction with
    | mem s hs =>
      obtain ⟨ε, hε, rfl⟩ := hs
      obtain ⟨y, hy⟩ := logTeich_dvd_of_ne_one hε η hη
      exact ⟨1, y, by rw [pow_one, ← map_mul, ← hy]⟩
    | one => exact ⟨0, 1, by simp⟩
    | mul s t _ _ hs ht =>
      obtain ⟨m, y, hy⟩ := hs
      obtain ⟨n, z, hz⟩ := ht
      exact ⟨m + n, y * z, by rw [pow_add, hy, hz, map_mul]; ring⟩
  obtain ⟨n, y, hy⟩ := h1
  obtain ⟨k, z, hz⟩ := IsLocalization.Away.surj (S := BcrisPlus p R) (p : Acris p R) x
  obtain ⟨g, hg⟩ := p_dvd_pow _ (theta_teich_sub_one η)
  rw [← hμ] at hg
  refine ⟨n + p * k, z * y * g ^ k, ?_⟩
  have e1 := congrArg (algebraMap (BcrisPlus p R) (Bcris p R)) hy
  have e2 := congrArg (algebraMap (BcrisPlus p R) (Bcris p R)) hz
  have e3 := congrArg (algebraMap (Acris p R) (Bcris p R)) hg
  simp only [map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at e1 e2 e3 hb ⊢
  rw [pow_add, pow_mul, e1, e3, ← e2, ← hb]
  ring
end MulPowEq.Bridge.CrisLoc.MulPowEqLemmas
