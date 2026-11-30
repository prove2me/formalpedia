-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.card_pos_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:33:46.400342+00:00
-- url     : https://prove2.me/submissions/87edf774-3809-4d65-9b5e-173dc9419949

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Theorems.hex_50.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_quad_evU
import Theorems.hex_38.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_quad_zero_of_support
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
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (z : PCoord ε → ℂ) (b : Bool) :
    (univ.filter (fun a => 0 < pev z a)).card ≤ (univ.filter fun a => ε a = b).card := by
  classical
  let Φ : ({a // 0 < pev z a} → ℂ) →ₗ[ℂ] ({j // ε j = b} → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (Subtype.val : {j // ε j = b} → Fin n)) ∘ₗ
      ((Matrix.mulVecLin (pevU z)) ∘ₗ pevExt z)
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    rw [Submodule.mem_bot]
    have hv : ∀ j, ε j = b → (pevU z *ᵥ pevExt z c) j = 0 := by
      intro j hj
      have e := congrFun hc ⟨j, hj⟩
      simpa [Φ, LinearMap.funLeft_apply] using e
    have h0 := quad_zero_of_support z b _ hv
    rw [quad_evU] at h0
    have h1 : ∑ a, ‖pevExt z c a‖ ^ 2 * pev z a = 0 := by exact_mod_cast h0
    have hterm : ∀ a, 0 ≤ ‖pevExt z c a‖ ^ 2 * pev z a := by
      intro a
      by_cases ha : 0 < pev z a
      · exact mul_nonneg (sq_nonneg _) ha.le
      · have e : pevExt z c a = 0 := by simp [pevExt, ha]
        simp [e]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hterm a)).mp h1
    funext x
    obtain ⟨a, ha⟩ := x
    have e := hz a (Finset.mem_univ a)
    have hext : pevExt z c a = c ⟨a, ha⟩ := by simp [pevExt, ha]
    rw [hext] at e
    have e2 : ‖c ⟨a, ha⟩‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp e with h | h
      · exact h
      · exact absurd h ha.ne'
    simpa using e2
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  first
  | simpa [Fintype.card_subtype] using hle
  | (simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at hle; convert hle using 2)
end ReciprocityTheory.ChartRestriction.DS
