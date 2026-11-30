-- Prove2me | solution 1 for GlobalTheory.JumpSets.jumpSetBound_of_realPlaceFacts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:07:18.867266+00:00
-- url     : https://prove2.me/submissions/8de4afd5-2157-4a96-b347-b493d3a6f2ec

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_67.hex_a6.Thm_GlobalTheory_JumpSets_realPlace_jumpCenter_nonneg
import Theorems.hex_ec.hex_b3.Thm_GlobalTheory_JumpSets_realPlace_etaSize_lt_size
import Theorems.hex_5b.hex_c6.Thm_GlobalTheory_JumpSets_jb_cloud
import Theorems.hex_49.hex_22.Thm_GlobalTheory_JumpSets_jb_low
import Theorems.hex_30.hex_9a.Thm_GlobalTheory_JumpSets_jb_block
import Theorems.hex_cb.hex_b5.Thm_GlobalTheory_JumpSets_jb_notin_cl
import Theorems.hex_60.hex_fa.Thm_GlobalTheory_JumpSets_jb_cloud_eq
import Theorems.hex_d8.hex_57.Thm_GlobalTheory_JumpSets_jb_low_eq
import Theorems.hex_0b.hex_e6.Thm_GlobalTheory_JumpSets_jb_block_eq
import Theorems.hex_89.hex_b3.Thm_GlobalTheory_JumpSets_jb_cloud_inj
import Theorems.hex_2b.hex_af.Thm_GlobalTheory_JumpSets_jb_low_inj
import Theorems.hex_9a.hex_76.Thm_GlobalTheory_JumpSets_jb_block_inj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
namespace GlobalTheory.JumpSets
theorem _root_.solution {L : SizeData₂ D} (h : ∀ j, 1 ≤ j → j ≤ D.R.m → ∀ ρ, JFacts L j ρ) : CloudCentreDistance L := by
  intro j hj1 hjm ρ
  have F := h j hj1 hjm ρ
  have hcl : (cloudJ D j ρ).ncard = D.R.k - 1 := by
    rw [jb_cloud_eq, Set.ncard_range_of_injective (jb_cloud_inj F)]; simp
  have hlo : (lowJ D j ρ).ncard = D.R.m := by
    rw [jb_low_eq, Set.ncard_range_of_injective (jb_low_inj F)]; simp
  have hbl : (blockJ D).ncard = D.R.t := by
    rw [jb_block_eq, Set.ncard_range_of_injective jb_block_inj]; simp
  have hfc : (cloudJ D j ρ).Finite := by rw [jb_cloud_eq]; exact Set.finite_range _
  have hfl : (lowJ D j ρ).Finite := by rw [jb_low_eq]; exact Set.finite_range _
  have hfb : (blockJ D).Finite := by rw [jb_block_eq]; exact Set.finite_range _
  have hd1 : Disjoint (cloudJ D j ρ) (lowJ D j ρ) := by
    rw [Set.disjoint_left]
    intro q hc hl
    have h1 := (jb_cloud F hc).1
    have h2 := (jb_low F hl).2
    have h3 : ((q - c0 D : ℚ) : ℝ) ≤ ((|q - c0 D| : ℚ) : ℝ) := by exact_mod_cast le_abs_self _
    have h4 : ((sz D j ρ : ℚ) : ℝ) ≤ ((q - c0 D : ℚ) : ℝ) := by exact_mod_cast h1
    have h5 := realPlace_etaSize_lt_size F
    linarith
  have hd2 : Disjoint (cloudJ D j ρ ∪ lowJ D j ρ) (blockJ D) := by
    rw [Set.disjoint_left]
    intro q hq hb
    have h1 := jb_block hb
    have hc := realPlace_jumpCenter_nonneg F
    apply jb_notin_cl F _ hq
    simp only [c0] at h1 ⊢; linarith
  refine ⟨fun q hq => ?_, fun q hq => jb_low F hq, fun q hq => jb_block hq, hcl, hlo, ?_⟩
  · obtain ⟨h1, h2⟩ := jb_cloud F hq
    exact ⟨by exact_mod_cast h1, h2⟩
  · unfold Jp
    rw [Set.ncard_union_eq hd2 (hfc.union hfl) hfb, Set.ncard_union_eq hd1 hfc hfl, hcl, hlo, hbl]
    have := F.k_pos
    unfold Ranks.nV Ranks.r
    omega
end GlobalTheory.JumpSets
