-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.prodShift_eeV_of_capelli
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:18:59.918556+00:00
-- url     : https://prove2.me/submissions/1571fe93-0047-4508-895e-2b2c48da6888

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
import Theorems.hex_af.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_IsPolyN_norm
import Theorems.hex_c2.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sum_shift
import Theorems.hex_bf.hex_e8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_poly_coeff_eq_zero
import Theorems.hex_24.hex_d5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_IsPolyN_congr
import Theorems.hex_47.hex_84.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_adjVec_key
import Theorems.hex_74.hex_cc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_isPolyN_adjVec
import Theorems.hex_97.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_shiftPoly_natDegree_lt
import Theorems.hex_f6.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_shiftPoly_eval
import Theorems.hex_fa.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_shiftPoly_aeval
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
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
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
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
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {m : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (E : Fin (m + 1) → Fin (m + 1) → Module.End ℂ M) (hE : IsGlRep E)
    (θ : Fin (m + 1) → ℝ) (S : Submodule ℂ M)
    (hC : ∀ ω : ℂ, ∀ y ∈ S, Capelli.capelliC E ω y = (∏ t, (ω + ((θ t : ℝ) : ℂ))) • y)
    (f : Fin (m + 1) → M) (hf : ∀ c, f c ∈ S) : prodShift (eeV E) θ f = 0 := by
  classical
  obtain ⟨g, hg0, hg⟩ := (isPolyN_adjVec E f).norm
  have key : ∀ ω : ℂ, ∑ k ∈ range (m + 1 + 1), ω ^ k • (((if k < m + 1 then eeV E (g k) else 0) +
      if k = 0 then 0 else g (k - 1)) - (shiftPoly θ).coeff k • f) = 0 := by
    intro ω
    have h1 := adjVec_key E hE f ω
    have h2 : (fun b => Capelli.capelliC E ω (f b)) = (∏ t, (ω + ((θ t : ℝ) : ℂ))) • f := by
      funext b
      rw [hC ω (f b) (hf b)]
      rfl
    rw [h2, hg, map_sum] at h1
    simp only [map_smul] at h1
    rw [sum_shift, shiftPoly_eval, Finset.sum_smul, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
    rw [smul_sub, smul_assoc]
  have hcoef : ∀ k, k < m + 2 →
      eeV E (g k) + (if k = 0 then 0 else g (k - 1)) = (shiftPoly θ).coeff k • f := by
    intro k hk
    have h3 := poly_coeff_eq_zero _ key k hk
    rw [sub_eq_zero] at h3
    rw [← h3]
    congr 1
    by_cases h : k < m + 1
    · rw [if_pos h]
    · rw [if_neg h, hg0 k (by omega), map_zero]
  have tele : ∀ (w : ℕ → (Fin (m + 1) → M)) (N : ℕ),
      ∑ k ∈ range (N + 1), (-(w k) + if k = 0 then 0 else w (k - 1)) = -w N := by
    intro w N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, if_neg (Nat.succ_ne_zero N), Nat.add_sub_cancel]
      abel
  have step : ∀ k ∈ range (m + 2), ((shiftPoly θ).coeff k • (-eeV E) ^ k) f =
      -(((-eeV E) ^ (k + 1)) (g k)) + if k = 0 then 0 else ((-eeV E) ^ (k - 1 + 1)) (g (k - 1)) := by
    intro k hk
    have e1 : ((shiftPoly θ).coeff k • (-eeV E) ^ k) f =
        ((-eeV E) ^ k) (eeV E (g k)) + ((-eeV E) ^ k) (if k = 0 then 0 else g (k - 1)) := by
      rw [LinearMap.smul_apply, ← map_smul ((-eeV E) ^ k), ← hcoef k (Finset.mem_range.1 hk), map_add]
    have e2 : ((-eeV E) ^ k) (eeV E (g k)) = -(((-eeV E) ^ (k + 1)) (g k)) := by
      rw [pow_succ, Module.End.mul_apply, LinearMap.neg_apply, map_neg, neg_neg]
    rw [e1, e2]
    congr 1
    by_cases h0 : k = 0
    · subst h0; simp
    · rw [if_neg h0, if_neg h0, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
  have hzero : (Polynomial.aeval (-eeV E) (shiftPoly θ)) f = 0 := by
    rw [Polynomial.aeval_eq_sum_range' (shiftPoly_natDegree_lt θ), LinearMap.sum_apply,
      Finset.sum_congr rfl step, tele, hg0 (m + 1) le_rfl, map_zero, neg_zero]
  have hP : prodShift (eeV E) θ = (-1) ^ (m + 1) * Polynomial.aeval (-eeV E) (shiftPoly θ) := by
    rw [shiftPoly_aeval, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨m + 1, rfl⟩, one_mul]
  rw [hP, Module.End.mul_apply, hzero, map_zero]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
