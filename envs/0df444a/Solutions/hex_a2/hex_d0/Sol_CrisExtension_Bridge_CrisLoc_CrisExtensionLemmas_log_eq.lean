-- Prove2me | solution 1 for CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas.log_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:28.166711+00:00
-- url     : https://prove2.me/submissions/a573a7d5-86aa-4d3c-b981-fff8125909db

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
import Theorems.hex_86.hex_54.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_p_mem_jac
import Theorems.hex_57.hex_fa.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_exists_one_add_pow
import Theorems.hex_9a.hex_7c.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_isUnit_one_add
import Theorems.hex_2e.hex_69.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_p_mem_jac
import Theorems.hex_e3.hex_5d.Thm_Reformulated_AutPerF_Acris_eq_zero_of_forall_dvd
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
theorem _root_.solution (u : Ainf p R) (hu : Ainf.theta p R u = 1) (a : Acris p R)
    (ha : a ∈ jacobson (⊥ : Ideal (Acris p R)))
    (h : algebraMap (Ainf p R) (Acris p R) u - 1 = p * a) :
    ∃ L : Acris p R, IsUnit L ∧ Acris.log u hu = p * a * L := by
  have hp : p.Prime := Fact.out
  set U := algebraMap (Ainf p R) (Acris p R) u with hU
  have step : ∀ (n : ℕ) (w : Acris p R), ∃ c : Acris p R,
      U ^ p ^ n - 1 = (p : Acris p R) ^ n * (p * a * w) →
      U ^ p ^ (n + 1) - 1 = (p : Acris p R) ^ (n + 1) * (p * a * (w + p ^ n * (a * c))) := by
    intro n w
    obtain ⟨s, hs⟩ := exists_one_add_pow hp (U ^ p ^ n - 1)
    refine ⟨w * (w * (U ^ p ^ n - 1) ^ (p - 2) + p * w * s), fun hy => ?_⟩
    rw [add_sub_cancel, ← pow_mul, ← pow_succ,
      show p - 1 = (p - 2) + 1 by have := hp.two_le; omega, pow_succ _ (p - 2)] at hs
    rw [hs]
    generalize (U ^ p ^ n - 1) ^ (p - 2) = t
    rw [hy]
    ring
  choose c hc using step
  let W : ℕ → Acris p R := fun n => Nat.rec 1 (fun n w => w + p ^ n * (a * c n w)) n
  have W0 : W 0 = 1 := rfl
  have WS : ∀ n, W (n + 1) = W n + p ^ n * (a * c n (W n)) := fun n => rfl
  have hW : ∀ n, U ^ p ^ n - 1 = (p : Acris p R) ^ n * (p * a * W n) := by
    intro n
    induction n with
    | zero => rw [W0]; simpa using h
    | succ n ih => rw [WS]; exact hc n _ ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := span {(p : Acris p R)}) W (fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [WS, ← sub_sub]
      exact dvd_sub ih ((pow_dvd_pow _ hn).mul_right _))
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at hL
  refine ⟨L, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hL 1
    rw [show W 1 = _ from WS 0, W0] at hd
    have : L = 1 + (a * c 0 1 - p * d) := by linear_combination -hd
    rw [this]
    exact isUnit_one_add (sub_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ p_mem_jac))
  · rw [← sub_eq_zero]
    refine Acris.eq_zero_of_forall_dvd fun n => ?_
    obtain ⟨l, hl, hl'⟩ := Acris.exists_quot u hu n
    have h1 := congrArg (algebraMap (AcrisZero p R) (Acris p R)) hl
    rw [map_mul, map_pow, map_natCast, map_sub, map_pow, map_one, ← IsScalarTower.algebraMap_apply,
      ← hU, hW] at h1
    have h2 := Acris.p_pow_mul_cancel n h1
    have h3 : (p : Acris p R) ^ n ∣ Acris.log u hu - algebraMap (AcrisZero p R) _ l :=
      (Acris.eval_eq_zero_iff n _).1 (by rw [map_sub, hl', Acris.eval_algebraMap, sub_self])
    have : Acris.log u hu - p * a * L =
        (Acris.log u hu - algebraMap (AcrisZero p R) _ l) + p * a * (W n - L) := by
      rw [h2]; ring
    rw [this]
    exact dvd_add h3 ((hL n).mul_left _)
end CrisExtension.Bridge.CrisLoc.CrisExtensionLemmas
