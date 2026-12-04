-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.blockCovol_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:41:32.29257+00:00
-- url     : https://prove2.me/submissions/190cb128-f8c3-4aab-a13f-b76d636dbef6

import Mathlib
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_16.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBR
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Theorems.hex_9c.hex_36.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_aa_sq
import Theorems.hex_a2.hex_41.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_int_mem_IIm
import Theorems.hex_f9.hex_a0.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem_Ahalf
import Theorems.hex_01.hex_48.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem__Im_6023eb128aa4
import Theorems.hex_7f.hex_bf.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_hA1
import Theorems.hex_e8.hex_e2.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem_cLatIm
import Theorems.hex_5e.hex_62.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_hA2
import Theorems.hex_df.hex_d9.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_fd_cLatIm
import Theorems.hex_7f.hex_57.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_reImE_apply
import Theorems.hex_7f.hex_3b.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_reImE_mp
import Theorems.hex_0a.hex_79.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_reImE_symm_add
import Theorems.hex_d2.hex_17.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_absNorm_Ahalf
import Theorems.hex_18.hex_d2.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_realId
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_31.hex_a7.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_mem_inv_coe
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_8f.hex_3e.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_aaD_ne_zero
import Theorems.hex_b2.hex_23.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_absNorm_aaD
import Theorems.hex_10.hex_63.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_dF_pos
import Theorems.hex_24.hex_66.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_discrF_eq
import Theorems.hex_a5.hex_50.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_fib2
import Theorems.hex_7d.hex_7a.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_idealBlock
import Theorems.hex_49.hex_44.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_mem_closure_embV
import Theorems.hex_06.hex_bc.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_realIdealBlock
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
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
import Theorems.hex_b0.hex_b9.Thm_WlocSk_NB_mk_ee
import Theorems.hex_06.hex_18.Thm_WlocSk_NB_mk_es
import Theorems.hex_79.hex_78.Thm_WlocSk_NB_mk_ew
import Theorems.hex_79.hex_82.Thm_WlocSk_NB_mk_se
import Theorems.hex_44.hex_eb.Thm_WlocSk_NB_mk_ss
import Theorems.hex_f4.hex_d2.Thm_WlocSk_NB_mk_sw
import Theorems.hex_31.hex_34.Thm_WlocSk_NB_mk_we
import Theorems.hex_13.hex_61.Thm_WlocSk_NB_mk_ws
import Theorems.hex_ae.hex_f0.Thm_WlocSk_NB_mk_ww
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] WlocSk.NB.mk_ee
attribute [local simp] WlocSk.NB.mk_es
attribute [local simp] WlocSk.NB.mk_ew
attribute [local simp] WlocSk.NB.mk_se
attribute [local simp] WlocSk.NB.mk_ss
attribute [local simp] WlocSk.NB.mk_sw
attribute [local simp] WlocSk.NB.mk_we
attribute [local simp] WlocSk.NB.mk_ws
attribute [local simp] WlocSk.NB.mk_ww



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
open Formalism.L2.SG.NGCut.LeadingMinorIntegrality (dI mem_inv_coe dI_ne_bot star_mem_inv)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FIE" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
local notation "FIF" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.F)) D.host.F
variable (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution (u : D.what₂.Word) (a : Fin D.R.rS) :
    Countable (cLat X u (Sum.inr (Sum.inr a))) ∧
    (∃ F : Set (CSpc (InfinitePlace X.B.I.F) D.R.k (Sum.inr (Sum.inr a) : CBlk D.R.rS)), MeasurableSet F ∧
      ∀ v, ∃! b : cLat X u (Sum.inr (Sum.inr a)),
        (b : CSpc (InfinitePlace X.B.I.F) D.R.k (Sum.inr (Sum.inr a) : CBlk D.R.rS)) + v ∈ F) ∧
    ∀ F : Set (CSpc (InfinitePlace X.B.I.F) D.R.k (Sum.inr (Sum.inr a) : CBlk D.R.rS)), MeasurableSet F →
      (∀ v, ∃! b : cLat X u (Sum.inr (Sum.inr a)),
        (b : CSpc (InfinitePlace X.B.I.F) D.R.k (Sum.inr (Sum.inr a) : CBlk D.R.rS)) + v ∈ F) →
        cMeas (InfinitePlace X.B.I.F) D.R.k (Sum.inr (Sum.inr a)) F = ENNReal.ofReal (cVal X u (Sum.inr (Sum.inr a))) := by
  have hcE : Countable D.host.E := by
    let b := Module.finBasis ℚ D.host.E
    exact Function.Injective.countable b.equivFun.injective
  refine ⟨?_, fd_cLatIm X u a, fun F hF hFd => ?_⟩
  · exact Function.Surjective.countable
      (f := fun t : Ssub a => (⟨imVHom X t, (mem_cLatIm X u a _).2 ⟨t, t.2, rfl⟩⟩ : cLat X u (Sum.inr (Sum.inr a))))
      (fun ⟨y, hy⟩ => by obtain ⟨t, ht, rfl⟩ := (mem_cLatIm X u a y).1 hy; exact ⟨⟨t, ht⟩, rfl⟩)

  set Γ := ΓIm X a with hΓ
  have : Countable Γ := by
    refine Function.Surjective.countable (f := fun t : (IIm a : Submodule (𝓞 D.host.E) D.host.E).toAddSubgroup =>
      (⟨reImHom X (embVHom X t), (mem_ΓIm X a _).2 ⟨t, t.2, rfl⟩⟩ : Γ)) ?_
    rintro ⟨g, hg⟩
    obtain ⟨t, ht, rfl⟩ := (mem_ΓIm X a g).1 hg
    exact ⟨⟨t, ht⟩, rfl⟩
  set A₂ : AddSubgroup (InfinitePlace X.B.I.F → ℝ) := (Ssub a).map (imVHom X) with hA₂def
  have hA₂mem : ∀ y, y ∈ A₂ ↔ y ∈ cLat X u (Sum.inr (Sum.inr a)) := by
    intro y; rw [mem_cLatIm, hA₂def, AddSubgroup.mem_map]
  have hA₂ : ∀ y, y ∈ A₂ ↔ ((0 : InfinitePlace X.B.I.F → ℝ), y) ∈ Γ := fun y => (hA₂mem y).trans (hA2 X u a y)
  have hd₂ : ∀ y : InfinitePlace X.B.I.F → ℝ, ∃! c : A₂, (c : InfinitePlace X.B.I.F → ℝ) + y ∈ F := by
    intro y
    obtain ⟨⟨b, hb⟩, hbF, hu⟩ := hFd y
    refine ⟨⟨b, (hA₂mem b).2 hb⟩, hbF, ?_⟩
    rintro ⟨c, hc⟩ hcF
    have := hu ⟨c, (hA₂mem c).1 hc⟩ hcF
    have h' : c = b := congrArg Subtype.val this
    exact Subtype.ext h'

  obtain ⟨F₁, hF₁, hd₁⟩ := (realIdealBlock X (Units.mk0 (Ahalf a) (by
      intro h
      have : (2⁻¹ : D.host.F) ∈ Ahalf a := (mem_Ahalf a _).2 (by
        rw [mul_inv_cancel₀ two_ne_zero, Subfield.coe_one]
        exact int_mem_IIm a 1)
      rw [h, FractionalIdeal.mem_zero_iff] at this
      exact two_ne_zero (inv_eq_zero.1 this)))).1
  have hF₁v := (realIdealBlock X (Units.mk0 (Ahalf a) (by
      intro h
      have : (2⁻¹ : D.host.F) ∈ Ahalf a := (mem_Ahalf a _).2 (by
        rw [mul_inv_cancel₀ two_ne_zero, Subfield.coe_one]
        exact int_mem_IIm a 1)
      rw [h, FractionalIdeal.mem_zero_iff] at this
      exact two_ne_zero (inv_eq_zero.1 this)))).2 F₁ hF₁ hd₁
  have hA₁ : ∀ x, x ∈ reLat X (Ahalf a) ↔ ∃ y, (x, y) ∈ Γ := hA1 X a

  have hI0 : aaD D a * aaD D a ≠ 0 := mul_ne_zero (aaD_ne_zero X a) (aaD_ne_zero X a)
  obtain ⟨-, ⟨K0, hK0, hK0d⟩, hK0v⟩ := idealBlock X (aaD D a * aaD D a) hI0
  have hK0vol := hK0v K0 hK0 hK0d
  set K := (reImE X).symm ⁻¹' K0 with hKdef
  have hK : MeasurableSet K := (reImE X).symm.measurable hK0
  have hKd : ∀ g, ∃! γ : Γ, (γ : (InfinitePlace X.B.I.F → ℝ) × (InfinitePlace X.B.I.F → ℝ)) + g ∈ K := by
    intro g
    obtain ⟨⟨c, hc⟩, hcK, hu⟩ := hK0d ((reImE X).symm g)
    obtain ⟨t, ht, rfl⟩ := (mem_closure_embV X _ c).1 hc
    rw [aa_sq] at ht
    refine ⟨⟨reImHom X (embVHom X t), (mem_ΓIm X a _).2 ⟨t, ht, rfl⟩⟩, ?_, ?_⟩
    · show (reImE X).symm (reImHom X (embVHom X t) + g) ∈ K0
      rw [reImE_symm_add, ← reImE_apply, MeasurableEquiv.symm_apply_apply]; exact hcK
    · rintro ⟨γ, hγ⟩ hγK
      obtain ⟨t', ht', rfl⟩ := (mem_ΓIm X a γ).1 hγ
      have h1 : embVHom X t' ∈ AddSubgroup.closure (embV X '' ((aaD D a * aaD D a : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) : Set D.host.E)) :=
        (mem_closure_embV X _ _).2 ⟨t', by rw [aa_sq]; exact ht', rfl⟩
      have h2 : ((⟨embVHom X t', h1⟩ : AddSubgroup.closure (embV X '' ((aaD D a * aaD D a : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) : Set D.host.E))) :
          InfinitePlace X.B.I.F → ℂ) + (reImE X).symm g ∈ K0 := by
        have : (reImE X).symm (reImHom X (embVHom X t') + g) ∈ K0 := hγK
        rwa [reImE_symm_add, ← reImE_apply, MeasurableEquiv.symm_apply_apply] at this
      have h3 := hu _ h2
      have h4 : embVHom X t' = embVHom X t := congrArg Subtype.val h3
      apply Subtype.ext
      show reImHom X (embVHom X t') = reImHom X (embVHom X t)
      rw [h4]
  have hfib := fib2 (volume : Measure (InfinitePlace X.B.I.F → ℝ)) Γ (reLat X (Ahalf a)) A₂ hA₁ hA₂ F₁ F hF₁ hF
    (fun v => by simpa using hd₁ v) hd₂ K hK hKd
  have hKv : (volume.prod volume : Measure ((InfinitePlace X.B.I.F → ℝ) × (InfinitePlace X.B.I.F → ℝ))) K = volume K0 :=
    (reImE_mp X).symm.measure_preimage hK0.nullMeasurableSet
  rw [hKv, hK0vol, hF₁v] at hfib

  show (volume : Measure (InfinitePlace X.B.I.F → ℝ)) F = _
  have hd := dF_pos X
  set m : ℝ := (D.R.rS : ℝ) - (a : ℕ) with hm
  have hB : 0 < ((FractionalIdeal.absNorm (Ahalf a) : ℚ) : ℝ) * √|(discr D.host.F : ℝ)| := by
    rw [absNorm_Ahalf X a]
    have : 0 < √|(discr D.host.F : ℝ)| := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero D.host.F))
    positivity
  have hval : ((FractionalIdeal.absNorm (aaD D a * aaD D a) : ℚ) : ℝ) * 2⁻¹ ^ Fintype.card (InfinitePlace X.B.I.F) *
      |(discr X.B.I.F : ℝ)| = cVal X u (Sum.inr (Sum.inr a)) *
        (((FractionalIdeal.absNorm (Ahalf a) : ℚ) : ℝ) * √|(discr D.host.F : ℝ)|) := by
    rw [map_mul, Rat.cast_mul, absNorm_aaD X, absNorm_Ahalf X a, ← discrF_eq X]
    show _ = |(discr X.B.I.F : ℝ)| ^ ((1 / 2 : ℝ) - 2 * m) * _
    exact realId hd m _
  have hcv : 0 ≤ cVal X u (Sum.inr (Sum.inr a)) := Real.rpow_nonneg (abs_nonneg _) _
  rw [hval, ENNReal.ofReal_mul hcv, mul_comm] at hfib
  exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 hB).ne' ENNReal.ofReal_ne_top).1 hfib).symm
end Formalism.L2.SG.Pf.NcReal.JX.CovB
