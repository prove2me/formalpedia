-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.coordG_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:10:03.508412+00:00
-- url     : https://prove2.me/submissions/de1a4da9-cbaf-4c48-926f-c4573813b33c

import Definitions.hex_20.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GraphTransport4
import Definitions.hex_3e.hex_db.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CoordGHolds
import Theorems.hex_a2.hex_5c.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gamR_sep
import Theorems.hex_e8.hex_2d.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_isomD_iffG
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_0d.hex_5a.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_coordW_comp
import Theorems.hex_42.hex_ac.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP
import Theorems.hex_c5.hex_e6.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_z_mem
import Theorems.hex_93.hex_5f.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gamR_image
import Theorems.hex_6b.hex_21.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_graph_transport4
import Theorems.hex_64.hex_b4.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_mmInt_G
import Theorems.hex_41.hex_01.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_unit_gramH_of
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_50.hex_12.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_sends_omP__b39a7819f8a5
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution : CoordG := by
  unfold CoordG
  intro F _ _ _ E _ _ _ _ M g hsplit r n V _ _ H _ t₁ f₂ f₂' φ φ' hyp hD0 hDu hZZ
  obtain ⟨hGen, hF₂, hF₂', hId, hS, hS'⟩ := hyp
  have hTerm := hGen.1
  have hFr := hTerm.2.1
  have hFr' := hTerm.2.2.1
  have hF₁ : MainNotions.ThinScalesBound.FrameK H t₁.f t₁.T := ⟨hFr.2.1, hFr.2.2.1⟩
  have hF₁' : MainNotions.ThinScalesBound.FrameK H t₁.f' t₁.T' := ⟨hFr'.2.1, hFr'.2.2.1⟩
  have hDu₁ : IsUnit (H.Dl t₁.f t₁.f' (r + 1)) := hTerm.2.2.2.1
  have hg₁ : GoodG H g t₁ := ⟨hsplit, hF₁, hF₁', hDu₁, unit_gramH_of H hsplit hF₁ hF₁' hDu₁ hD0⟩
  have hD0₂ : H.Dl f₂ f₂' r = 0 := by
    have e := hId.2.2.2.2.2
    rw [hD0, zero_mul] at e
    exact (hDu₁.mul_left_eq_zero).mp e.symm
  set t₂ : Term V M r := { abelian₂ := ⊥, f := f₂, f' := f₂', T := t₁.T, T' := t₁.T' } with ht₂
  have hg₂ : GoodG H g t₂ :=
    ⟨hsplit, hF₂, hF₂', hDu, unit_gramH_of H hsplit (t := t₂) hF₂ hF₂' hDu hD0₂⟩
  have hMM : MMInt H t₂ := mmInt_G H hg₂ hFr.2.2.2.1 (hTerm.2.2.2.2.2 g hsplit).2.1 hZZ
  have hz : φ (H.mkW t₁.f ⟨_, z_mem H t₁.f t₁.T hg₁.2.1⟩) =
      H.mkW t₂.f ⟨_, z_mem H t₂.f t₂.T hg₂.2.1⟩ := by
    have e := hS ⟨_, z_mem H t₁.f t₁.T hg₁.2.1⟩ ⟨_, z_mem H t₂.f t₂.T hg₂.2.1⟩ rfl rfl
    rwa [one_smul, one_smul] at e
  have hz' : φ' (H.mkW t₁.f' ⟨_, z_mem H t₁.f' t₁.T' hg₁.2.2.1⟩) =
      H.mkW t₂.f' ⟨_, z_mem H t₂.f' t₂.T' hg₂.2.2.1⟩ := by
    have e := hS' ⟨_, z_mem H t₁.f' t₁.T' hg₁.2.2.1⟩ ⟨_, z_mem H t₂.f' t₂.T' hg₂.2.2.1⟩ rfl rfl
    rwa [one_smul, one_smul] at e
  have ho := sends_omP H φ hDu₁ hDu hId.2.2.2.1
  have ho' := sends_omP' H φ' hDu₁ hDu hId.2.2.2.2.1
  have hP : ∀ w, PcG H hg₂ (φ w) = PcG H hg₁ w :=
    fun w => coordW_comp H φ hId.1 _ _ _ _ _ _ _ _ hz ho w
  have hP' : ∀ w, PcG' H hg₂ (φ' w) = PcG' H hg₁ w :=
    fun w => coordW_comp H φ' hId.2.1 _ _ _ _ _ _ _ _ ho' hz' w
  have hinj := gamR_sep H hg₁ hg₂ hD0 hD0₂ rfl rfl φ φ' hz ho hz' ho'
  apply Nat.card_congr
  refine Equiv.subtypeEquiv
    ⟨fun θ => (PsiG H hg₁).symm.trans (θ.trans (PsiG H hg₂)),
      fun ψ => (PsiG H hg₁).trans (ψ.trans (PsiG H hg₂).symm),
      fun θ => by ext x; simp, fun ψ => by ext x; simp⟩ ?_
  intro θ
  have hGR := graph_transport4 (PsiG H hg₁).toEquiv (PsiG H hg₂).toEquiv θ.toEquiv φ φ'
    (PcG H hg₁) (PcG H hg₂) (PcG' H hg₁) (PcG' H hg₂) _ _ _ _ (gamR_image H hg₁) (gamR_image H hg₂)
    hP hP' hinj
  constructor
  · rintro ⟨-, -, hI, -, hG⟩
    exact ⟨(isomD_iffG H hg₁ hg₂ θ).1 hI, hGR.1 (hG g hsplit)⟩
  · rintro ⟨hI, hG⟩
    refine ⟨hDu, hMM, (isomD_iffG H hg₁ hg₂ θ).2 hI,
      fun h => (Option.some_ne_none g (hsplit.symm.trans h)).elim, ?_⟩
    intro g' hg'
    rw [hsplit] at hg'
    obtain rfl := Option.some.inj hg'
    exact hGR.2 hG
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
