-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.sigPar_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:48.391604+00:00
-- url     : https://prove2.me/submissions/41c21bfb-0505-4416-b69b-ad9240fc701e

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (τ : D.what₂.Tau) (i : ℕ) (hi : i + 1 < D.R.k - 1 + D.R.m) :
    (((Formalism.BasicNotions.DV.sigPar D τ (i + 1) : ℚ) : ℝ)) + 1 ≤ ((Formalism.BasicNotions.DV.sigPar D τ i : ℚ) : ℝ) := by
  have hm2 := D.R.two_le_m
  by_cases h1 : i + 1 < D.R.k - 1
  · have e1 : Formalism.BasicNotions.DV.sigPar D τ i = (D.hc τ).v ⟨i, by omega⟩ := by
      unfold Formalism.BasicNotions.DV.sigPar; rw [dif_pos (by omega)]
    have e2 : Formalism.BasicNotions.DV.sigPar D τ (i + 1) = (D.hc τ).v ⟨i + 1, h1⟩ := by
      unfold Formalism.BasicNotions.DV.sigPar; rw [dif_pos h1]
    have a1 := (D.hc τ).u_gt_v ⟨i + 1, h1⟩
    have a2 := (D.hc τ).v_gt_u ⟨i, by omega⟩
    have lt : (D.hc τ).v ⟨i + 1, h1⟩ < (D.hc τ).v ⟨i, by omega⟩ := lt_trans a1 a2
    obtain ⟨z1, hz1⟩ := (D.hc τ).v_int ⟨i + 1, h1⟩
    obtain ⟨z2, hz2⟩ := (D.hc τ).v_int ⟨i, by omega⟩
    rw [e1, e2, hz1, hz2]
    rw [hz1, hz2] at lt
    have : z1 < z2 := by exact_mod_cast lt
    have : z1 + 1 ≤ z2 := this
    push_cast
    exact_mod_cast this
  · by_cases h2 : i + 1 = D.R.k - 1
    · have hk2 : 2 ≤ D.R.k := by omega
      have e1 : Formalism.BasicNotions.DV.sigPar D τ i = (D.hc τ).v ⟨i, by omega⟩ := by
        unfold Formalism.BasicNotions.DV.sigPar; rw [dif_pos (by omega)]
      have e2 : Formalism.BasicNotions.DV.sigPar D τ (i + 1) = -(D.hc τ).b ⟨0, by omega⟩ := by
        unfold Formalism.BasicNotions.DV.sigPar; rw [dif_neg (by omega), dif_pos (by omega)]
        congr 2; ext; simp; omega
      have a2 := (D.hc τ).v_gt_u ⟨i, by omega⟩
      have a3 := (D.hc τ).u_last_gt (by omega) (by omega)
      have a2' : (D.hc τ).u ⟨D.R.k - 1, by omega⟩ < (D.hc τ).v ⟨i, by omega⟩ := by
        have : (⟨i + 1, by omega⟩ : Fin D.R.k) = ⟨D.R.k - 1, by omega⟩ := by ext; simp; omega
        rw [← this]; exact a2
      have lt : -(D.hc τ).b ⟨0, by omega⟩ < (D.hc τ).v ⟨i, by omega⟩ := lt_trans a3 a2'
      obtain ⟨z1, hz1⟩ := (D.hc τ).b_int ⟨0, by omega⟩
      obtain ⟨z2, hz2⟩ := (D.hc τ).v_int ⟨i, by omega⟩
      rw [e1, e2, hz1, hz2]
      rw [hz1, hz2] at lt
      have : -z1 < z2 := by exact_mod_cast lt
      have : -z1 + 1 ≤ z2 := this
      push_cast
      exact_mod_cast this
    · have e1 : Formalism.BasicNotions.DV.sigPar D τ i = -(D.hc τ).b ⟨i - (D.R.k - 1), by omega⟩ := by
        unfold Formalism.BasicNotions.DV.sigPar; rw [dif_neg (by omega), dif_pos (by omega)]
      have e2 : Formalism.BasicNotions.DV.sigPar D τ (i + 1) = -(D.hc τ).b ⟨i - (D.R.k - 1) + 1, by omega⟩ := by
        unfold Formalism.BasicNotions.DV.sigPar; rw [dif_neg (by omega), dif_pos (by omega)]
        congr 2; ext; simp; omega
      have g1 := (D.hc τ).gap_be ⟨i - (D.R.k - 1), by omega⟩
      have g2 := (D.hc τ).gap_eb ⟨i - (D.R.k - 1), by omega⟩ (by simp; omega)
      have ht : (0:ℚ) ≤ D.R.t := Nat.cast_nonneg _
      rw [e1, e2]
      have : (D.hc τ).b ⟨i - (D.R.k - 1), by omega⟩ + 1 ≤ (D.hc τ).b ⟨i - (D.R.k - 1) + 1, by omega⟩ := by
        linarith
      have : ((D.hc τ).b ⟨i - (D.R.k - 1), by omega⟩ : ℝ) + 1 ≤ ((D.hc τ).b ⟨i - (D.R.k - 1) + 1, by omega⟩ : ℝ) := by
        exact_mod_cast this
      push_cast
      linarith
end Formalism.MainNotions.DIV.Proofs.HHParts
