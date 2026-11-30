-- Prove2me | solution 1 for CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:30:58.847852+00:00
-- url     : https://prove2.me/submissions/e0bb9cad-2ebf-4328-9c85-75624504c2d9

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
import Theorems.hex_10.hex_c4.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_exists_pow_eq_p_mul
import Theorems.hex_6b.hex_e9.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_mem_jac_of_theta
import Theorems.hex_de.hex_87.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_exists_pow_eq_p_mul
import Theorems.hex_64.hex_47.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_mem_jac_of_theta
import Theorems.hex_a2.hex_d0.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_log_eq
import Theorems.hex_18.hex_46.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_teich_pow_sub_one
import Theorems.hex_c1.hex_1e.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_exists_primitive
import Theorems.hex_f8.hex_08.Thm_P2M_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_logTeich_padicPow__92f1e2da8a9e
import Theorems.hex_94.hex_3f.Thm_Reformulated_AutPerF_Acris_logTeich_pow
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_ae.hex_8f.Thm_Reformulated_AutPerF_Bcris_logTeich_pow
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
open CrisExtension
noncomputable section
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisExtension.Bridge CrisExtension.Bridge.CrisLoc CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
namespace CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
theorem _root_.solution [IsDomain R] (e : Tilt p R) (he : e.untilt = 1) (hne : e ≠ 1) {B : Type} [CommRing B]
    (g : Acris p R →+* B)
    (hg : IsUnit (g (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e - 1)))) :
    ∃ F : Bcris p R →+* B, ∀ x : Acris p R, F (algebraMap _ _ x) = g x := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ : ∃ n, Tilt.seq n e ≠ 1 := by
    by_contra hc
    push_neg at hc
    exact hne (Tilt.ext_seq fun n => by rw [hc, map_one])
  obtain ⟨e', k, rfl, he', h1⟩ := exists_primitive n e he hn
  have hg' : IsUnit (g (algebraMap (Ainf p R) (Acris p R) (Ainf.teich p e' - 1))) := by
    refine isUnit_of_dvd_unit (map_dvd g (map_dvd _ ?_)) hg
    rw [map_pow]
    exact sub_one_dvd_pow_sub_one _ _
  have hθx : Ainf.theta p R (Ainf.teich p e' - 1) = 0 := by
    rw [map_sub, map_one, Ainf.theta_teich, he', sub_self]
  have hpu : IsUnit (p : B) := by
    obtain ⟨z, -, hz⟩ := exists_pow_eq_p_mul _ hθx
    have := hg'.pow p
    rw [← map_pow, hz, map_mul, map_natCast] at this
    exact isUnit_of_mul_isUnit_left this
  obtain ⟨w, hw, hw'⟩ := teich_pow_sub_one e' he' h1
  let η : tateModule p R := ⟨e', he'⟩
  have hlog : IsUnit (g (Acris.logTeich η)) := by
    obtain ⟨L, hL, hL'⟩ := log_eq (Ainf.teich p (η ^ p).1)
      (by rw [Ainf.theta_teich]; exact (η ^ p).2) _
      (Ideal.mul_mem_right w _ (mem_jac_of_theta _ hθx))
      (by rw [← hw', SubmonoidClass.coe_pow, map_pow, map_pow])
    change Acris.logTeich (η ^ p) = _ at hL'
    rw [Acris.logTeich_pow] at hL'
    have h2 := congrArg g hL'
    simp only [map_mul, map_natCast] at h2
    have h3 : IsUnit ((p : B) * g (Acris.logTeich η)) := by
      rw [h2]
      exact (hpu.mul (hg'.mul (hw.map g))).mul (hL.map g)
    exact isUnit_of_mul_isUnit_right h3
  refine ⟨Bcris.lift (BcrisPlus.lift g hpu) (fun ε hε => ?_), fun x => ?_⟩
  · rw [BcrisPlus.lift_algebraMap]
    obtain ⟨a, ha⟩ := hε.padicPow_surjective η
    rw [← ha] at hlog
    exact isUnit_of_dvd_unit (map_dvd g (logTeich_padicPow' ε a)) hlog
  · rw [IsScalarTower.algebraMap_apply (Acris p R) (BcrisPlus p R) (Bcris p R),
      Bcris.lift_algebraMap, BcrisPlus.lift_algebraMap]
end CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
