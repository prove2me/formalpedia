-- Prove2me | solution 1 for CrisAway.Bridge.CrisLoc.CrisAwayLemmas.exists_assoc_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:31.343069+00:00
-- url     : https://prove2.me/submissions/bda3712d-7fcd-4530-b7f2-754ca480d05a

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
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_de.hex_0c.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_binom
import Theorems.hex_69.hex_dc.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_mem_jac
import Theorems.hex_59.hex_eb.Thm_Reformulated_AutPerF_Acris_eval_eq_zero_iff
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
import Theorems.hex_09.hex_23.Thm_Reformulated_AutPerF_mem_span_of_approx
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
open CrisAway
open Ideal Reformulated.AutPerF
open scoped Nat
open CrisAway.Bridge CrisAway.Bridge.CrisLoc CrisAway.Bridge.CrisLoc.CrisAwayLemmas
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] [Fact ¬IsUnit (p : R)] [IsAdicComplete (span {(p : R)}) R]
variable [IsDomain R] [CharZero R]
omit [IsDomain R] [CharZero R]
namespace CrisAway.Bridge.CrisLoc.CrisAwayLemmas
theorem _root_.solution (u : Ainf p R) (hu : Ainf.theta p R u = 1) :
    ∃ l : Acris p R, (p : Acris p R) ^ 2 * l = algebraMap (Ainf p R) _ u ^ p ^ 2 - 1 ∧
      Associated l (Acris.log u hu) := by
  have hp : p.Prime := Fact.out
  have h : ∀ n, ∃ l : Acris p R, (p : Acris p R) ^ n * l = algebraMap (Ainf p R) _ u ^ p ^ n - 1 ∧
      (p : Acris p R) ^ n ∣ Acris.log u hu - l := fun n => by
    obtain ⟨l, h1, h2⟩ := Acris.exists_quot u hu n
    refine ⟨algebraMap _ _ l, ?_, ?_⟩
    · have := congrArg (algebraMap (AcrisZero p R) (Acris p R)) h1
      rwa [map_mul, map_pow, map_natCast, map_sub, map_pow, map_one,
        ← IsScalarTower.algebraMap_apply] at this
    · rw [← Acris.eval_eq_zero_iff, map_sub, h2, Acris.eval_algebraMap, sub_self]
  choose l hl ht using h
  generalize Acris.log u hu = t at *
  generalize algebraMap (Ainf p R) (Acris p R) u = U at *
  have step : ∀ n, ∃ c, l (n + 3) = l (n + 2) * (1 + p ^ (n + 1) * c) := fun n => by
    obtain ⟨h, hh⟩ := binom hp ((p : Acris p R) ^ (n + 2) * l (n + 2))
    have e' : ((p : Acris p R) ^ (n + 2) * l (n + 2)) ^ p =
        ((p : Acris p R) ^ (n + 2) * l (n + 2)) ^ 2 * (p ^ (n + 2) * l (n + 2)) ^ (p - 2) := by
      rw [← pow_add, Nat.add_sub_cancel' hp.two_le]
    refine ⟨l (n + 2) * (p ^ (n + 2) * l (n + 2)) ^ (p - 2) + p * l (n + 2) * h,
      Acris.p_pow_mul_cancel (n + 3) ?_⟩
    have e2 : U ^ p ^ (n + 3) = (1 + (p : Acris p R) ^ (n + 2) * l (n + 2)) ^ p := by
      rw [hl, add_sub_cancel, ← pow_mul, ← pow_succ]
    rw [hl (n + 3), e2, hh, e']
    ring
  have hd : ∀ n, l 2 ∣ l (n + 2) := fun n => by
    induction n with
    | zero => exact dvd_rfl
    | succ n ih =>
      obtain ⟨c, hc⟩ := step n
      rw [show n + 1 + 2 = n + 3 from rfl, hc]
      exact ih.mul_right _
  refine ⟨l 2, hl 2, ?_⟩
  obtain ⟨z, hz⟩ := ht 2
  have hm : (p : Acris p R) * z ∈ span {l 2} := by
    refine mem_span_of_approx (p : Acris p R) (l 2)
      {x | ∃ n, (p : Acris p R) ^ (n + 1) * x = t - l (n + 2)} ?_ ⟨0, by rw [hz]; ring⟩
    rintro x ⟨n, hx⟩
    obtain ⟨c, hc⟩ := step n
    obtain ⟨W, hW⟩ := hd n
    obtain ⟨z, hz⟩ := ht (n + 3)
    refine ⟨W * c, p * z, ⟨n + 1, ?_⟩, Acris.p_pow_mul_cancel (n + 1) ?_⟩
    · rw [show n + 1 + 2 = n + 3 from rfl, hz]; ring
    · rw [hx]
      linear_combination hz + hc + (p : Acris p R) ^ (n + 1) * c * hW
  obtain ⟨a, ha⟩ := mem_span_singleton.1 hm
  have hu := Ideal.mem_jacobson_bot.1 (mem_jac (p := p) (R := R) (z := p) (n := 1) (by simp)) a
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  linear_combination -hz - (p : Acris p R) * ha
end CrisAway.Bridge.CrisLoc.CrisAwayLemmas
