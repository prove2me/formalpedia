-- Prove2me | solution 1 for GlobalTheory.LTTilt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:52:47.775987+00:00
-- url     : https://prove2.me/submissions/5d8e1ab6-2339-4109-b450-4bb2adbb1384

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Theorems.hex_92.hex_69.Thm_GlobalTheory_LTTilt_pow_sub_mem_of_hasSum
import Theorems.hex_45.hex_3d.Thm_GlobalTheory_LTTilt_existsUnique_isTiltOf
import Theorems.hex_86.hex_39.Thm_GlobalTheory_LTTilt_exists_tilt
import Theorems.hex_db.hex_94.Thm_P2M_GlobalTheory_LTTilt_isTiltOf__F_c26b99454cc7
import Theorems.hex_74.hex_b8.Thm_GlobalTheory_LTTilt_norm_untilt_lt_one
import Theorems.hex_64.hex_de.Thm_GlobalTheory_LTTilt_natCast_mem_span_intToOC
import Theorems.hex_b4.hex_f8.Thm_GlobalTheory_LTTilt_not_isUnit_intToOC
import Theorems.hex_d0.hex_7d.Thm_GlobalTheory_LTTilt_isTiltOf_eval
import Theorems.hex_75.hex_84.Thm_GlobalTheory_LTTilt_eval_compat
import Theorems.hex_21.hex_f1.Thm_GlobalTheory_LTTilt_norm_lt_one_of_compat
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
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_43.hex_36.Thm_GlobalTheory_MemLoc_Model_exists_tilt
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Prism GlobalTheory.AinfK Formalism.BasicNotions.Examples₂.LB
open GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
namespace GlobalTheory.LTTilt
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)) (hπ : Irreducible π)
    (F : PowerSeries ↥(OL K)) (hF : IsLubinTateSeries π F) (v : ℕ → OC l),
    (∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i F) * v (n + 1) ^ i : OC l) : ℂ_[l])) (v n : ℂ_[l])) →
    v 0 = 0 → v 1 ≠ 0 →
    ∃ x : OCb l, IsTiltOf (fK K) (intToOC K π) x v ∧ x ≠ 0 ∧ ‖((x.untilt : OC l) : ℂ_[l])‖ < 1 ∧ ¬ IsUnit x ∧
      (∀ x' : OCb l, IsTiltOf (fK K) (intToOC K π) x' v → x' = x) ∧
      (∀ (G : PowerSeries ↥(OL K)) (w : ℕ → OC l),
        (∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i G) * v n ^ i : OC l) : ℂ_[l])) (w n : ℂ_[l])) →
        ∃ z : OCb l, IsTiltOf (fK K) (intToOC K π) z w ∧ (∀ z' : OCb l, IsTiltOf (fK K) (intToOC K π) z' w → z' = z) ∧
          ∀ M : ℕ, z - ∑ i ∈ Finset.range M, red K (inO K (PowerSeries.coeff i G)) * x ^ i ∈ span {x ^ M}) ∧
      ∀ (g : ↥(GK K)) (u : ↥(OL K)),
        (∀ n, HasSum (fun i => ((intToOC K (PowerSeries.coeff i (lubinTateHom hπ hF hF u).toPowerSeries) *
          v n ^ i : OC l) : ℂ_[l])) ((Per.σO (g : GQ l) (v n) : OC l) : ℂ_[l])) →
        ∀ M : ℕ, Per.σF (g : GQ l) x - ∑ i ∈ Finset.range M,
          red K (inO K (PowerSeries.coeff i (lubinTateHom hπ hF hF u).toPowerSeries)) * x ^ i ∈ span {x ^ M} := by
  intro l _ K π hπ F hF v hS hv0 hv1
  set F' := PowerSeries.map (intToOC K) F with hF'
  have h0 : PowerSeries.constantCoeff F' = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF', PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF.constantCoeff_eq_zero, map_zero]
  have h1 : PowerSeries.coeff 1 F' = intToOC K π := by rw [hF', PowerSeries.coeff_map, hF.coeff_one]
  have hq : ∀ i, PowerSeries.coeff i (F' - PowerSeries.X ^ (l ^ fK K)) ∈ span {intToOC K π} := by
    intro i
    have h := hF.dvd_coeff_sub i
    rw [card_res] at h
    have := map_dvd (intToOC K) h
    rw [← PowerSeries.coeff_map, map_sub, map_pow, PowerSeries.map_X] at this
    exact Ideal.mem_span_singleton.2 this
  have hS' : ∀ n, HasSum (fun i => ((PowerSeries.coeff i F' * v (n + 1) ^ i : OC l) : ℂ_[l])) (v n : ℂ_[l]) := by
    intro n
    simpa only [hF', PowerSeries.coeff_map] using hS n
  have hπu := not_isUnit_intToOC K hπ
  have hfpos : 0 < fK K := Nat.pos_of_ne_zero (NeZero.ne (fK K))
  have hπl := natCast_mem_span_intToOC K hπ
  obtain ⟨x, hx, hx0, hxu, huniq, -⟩ := exists_tilt l (fK K) hfpos (intToOC K π)
    hπu hπl F' h0 h1 hq v hS' hv0 hv1
  refine ⟨x, hx, hx0, norm_untilt_lt_one hπu hπl hx hv0, hxu, huniq,
    fun G w hw => ?_,
    fun g u hg M => isTiltOf_eval K hπ hx hx0 _ hg (isTiltOf_σF hx (g : GQ l)) M⟩
  have hv : ∀ n, v (n + 1) ^ (l ^ fK K) - v n ∈ span {intToOC K π} := fun n =>
    pow_sub_mem_of_hasSum _ _ F' hq _ _ (hS' n)
  obtain ⟨z, hz, hzu⟩ := existsUnique_isTiltOf (fK K) hfpos (intToOC K π) hπu hπl w
    (eval_compat K hπ hv (norm_lt_one_of_compat K hπ hv hv0) G hw)
  exact ⟨z, hz, hzu, isTiltOf_eval K hπ hx hx0 G hw hz⟩
end GlobalTheory.LTTilt
