-- Prove2me | solution 1 for GlobalTheory.LTTilt.eval_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:58:14.149076+00:00
-- url     : https://prove2.me/submissions/ca91eb03-5c8e-48ca-9277-6298f9c9c5fb

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_8f.hex_61.Thm_GlobalTheory_LTTilt_mem_span_iff_norm
import Theorems.hex_1f.hex_52.Thm_GlobalTheory_LTTilt_norm_tail_le
import Theorems.hex_64.hex_de.Thm_GlobalTheory_LTTilt_natCast_mem_span_intToOC
import Theorems.hex_b4.hex_f8.Thm_GlobalTheory_LTTilt_not_isUnit_intToOC
import Theorems.hex_d0.hex_b1.Thm_GlobalTheory_LTTilt_pow_card_sub_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_cc.hex_a4.Thm_GlobalTheory_Decompl_Near_pow_mul
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Ideal
open GlobalTheory GlobalTheory.LTTilt
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB IsLocalRing
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LTTilt
theorem _root_.solution (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) {v : ℕ → OC l}
    (hv : ∀ n, v (n + 1) ^ (l ^ fK K) - v n ∈ span {intToOC K π}) (hv1 : ∀ n, ‖(v n : ℂ_[l])‖ < 1)
    (G : PowerSeries ↥(OL K)) {w : ℕ → OC l}
    (hw : ∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i G) * v n ^ i : OC l) : ℂ_[l])) (w n : ℂ_[l]))
    (n : ℕ) : w (n + 1) ^ (l ^ fK K) - w n ∈ span {intToOC K π} := by
  set P := intToOC K π with hP
  have hP0 : 0 < ‖(P : ℂ_[l])‖ := by
    rw [norm_pos_iff]
    intro h
    have := (mem_span_iff_norm P _).1 (natCast_mem_span_intToOC K hπ)
    rw [h, norm_zero] at this
    push_cast at this
    exact (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero : ((l : ℕ) : ℂ_[l]) ≠ 0)).not_ge this
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hP0 (max_lt (hv1 n) (hv1 (n + 1)))
  have tail : ∀ m, ‖(v m : ℂ_[l])‖ ≤ max ‖(v n : ℂ_[l])‖ ‖(v (n + 1) : ℂ_[l])‖ →
      Ideal.Quotient.mk (span {P}) (w m) =
        ∑ i ∈ Finset.range M, Ideal.Quotient.mk (span {P}) (intToOC K (PowerSeries.coeff i G)) *
          Ideal.Quotient.mk (span {P}) (v m) ^ i := by
    intro m hm
    simp only [← map_pow, ← map_mul, ← map_sum]
    rw [Ideal.Quotient.eq, mem_span_iff_norm]
    have := norm_tail_le (fun i => intToOC K (PowerSeries.coeff i G)) (v m) (w m) (hw m) M
    push_cast at this ⊢
    exact this.trans ((pow_le_pow_left₀ (norm_nonneg _) hm M).trans hM.le)
  have hR : Nontrivial (OC l ⧸ span {P}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rw [Ne, Ideal.span_singleton_eq_top]; exact not_isUnit_intToOC K hπ)
  have hlR : ((l : ℕ) : OC l ⧸ span {P}) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (span {P})), Ideal.Quotient.eq_zero_iff_mem]
    exact natCast_mem_span_intToOC K hπ
  haveI : CharP (OC l ⧸ span {P}) l := (CharP.charP_iff_prime_eq_zero (Fact.out : l.Prime)).2 hlR
  have hvq : Ideal.Quotient.mk (span {P}) (v (n + 1)) ^ (l ^ fK K) = Ideal.Quotient.mk (span {P}) (v n) := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.2 (hv n)
  have haq : ∀ c : ↥(OL K), Ideal.Quotient.mk (span {P}) (intToOC K c) ^ (l ^ fK K) =
      Ideal.Quotient.mk (span {P}) (intToOC K c) := fun c => by
    rw [← map_pow]
    exact Ideal.Quotient.eq.2 (pow_card_sub_mem K hπ c)
  rw [← Ideal.Quotient.eq, map_pow, tail (n + 1) (le_max_right _ _), tail n (le_max_left _ _),
    sum_pow_char_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, haq, ← pow_mul, mul_comm i, pow_mul, hvq]
end GlobalTheory.LTTilt
