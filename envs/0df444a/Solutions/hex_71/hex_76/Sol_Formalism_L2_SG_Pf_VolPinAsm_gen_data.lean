-- Prove2me | solution 1 for Formalism.L2.SG.Pf.VolPinAsm.gen_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:44.958628+00:00
-- url     : https://prove2.me/submissions/1ee5daf2-80fc-45cc-91e1-186142815467

import Mathlib
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
import Definitions.hex_c5.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RelativeIndexFlags_XflagEqMap
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_58.hex_0f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolPinAsm
import Definitions.hex_ae.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValG
import Definitions.hex_5a.hex_d4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FibreCounting
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f3.hex_9a.Thm_Formalism_L2_SG_Pf_RelativeIndexFlags_hT_span_left
import Theorems.hex_67.hex_57.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_coef_unique
import Theorems.hex_a6.hex_25.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_frame_indep
import Theorems.hex_b7.hex_40.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_conjT
import Theorems.hex_7e.hex_0c.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_inv
import Theorems.hex_97.hex_16.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_lo_mul
import Theorems.hex_aa.hex_f0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_sgnM_sq
import Theorems.hex_8a.hex_63.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tri_exists
import Theorems.hex_68.hex_c2.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_eq_of
import Theorems.hex_21.hex_a0.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_det
import Theorems.hex_64.hex_80.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_inv
import Theorems.hex_4c.hex_0d.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_mul
import Theorems.hex_ec.hex_77.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_up_sgn
import Theorems.hex_e5.hex_91.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_zhat_conj
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_86.hex_15.Thm_P2M_Formalism_L2_SG_Pf_mem_orth__87c6f3b26d72
import Theorems.hex_4a.hex_22.Thm_P2M_PI_UnitaryGroupMassFormula_ScalRelRepFree_mem_orth__4528501dc737
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open scoped Classical
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.VolPinAsm
theorem _root_.solution (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
    (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) {w : Point D.host.E (D.R.rS + 1)} {L U : MatR D}
    (hL : IsLoUni L) (hU : IsUpUni U) (hZu : IsUnit (Zhat F0 F'.fl).det)
    (hZ1 : Zhat F0 F'.fl * sgnM D.R.rS = L * ptMat w * U) (hGr : IsUnit (gramOf (gg F0 F'.fl)).det)
    (hT : ((Tu D u : ℕ) : D.host.E) ≠ 0) {Λ : Submodule (𝓞 D.host.E) (VS D).V}
    {s : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hs1 : s ∈ NLam Λ (lf D F0)) (hs2 : s ∈ NLam Λ F')
    {uu : MatR D} (hu : ∀ b, s (frame (lf D F0) b) = ∑ c, uu c b • frame (lf D F0) c)
    (a : GLR D) (ha : (a : MatR D) = L⁻¹ * uu.conjTranspose * L) :
    a ∈ StSet (ptMat w) ∧ tw F0 F'.fl L (hLu_of hL) hZu hGr a = s := by
  obtain ⟨⟨hiso, _⟩, hf1, hf2⟩ := hs1
  obtain ⟨⟨_, _⟩, hg1, hg2⟩ := hs2
  obtain ⟨uu0, huu0, hu0⟩ := tri_exists F0 s hf1 hf2
  obtain ⟨uu', huu', hu'⟩ := tri_exists F'.fl s hg1 hg2
  have heq : uu = uu0 := coef_unique (frame_indep F0 hT) (fun b => s (F0.fvec b)) uu uu0 hu hu0
  subst heq
  have hZc := zhat_conj F0 F'.fl s hiso uu uu' hu0 hu'
  set Z := Zhat F0 F'.fl with hZdef
  have hLu := hLu_of hL
  have hLi : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul _ hLu
  have hLL : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv _ hLu
  have hUi : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [up_det hU]; exact isUnit_one)
  have huH : IsUnit uu.conjTranspose.det := by rw [Matrix.det_conjTranspose, up_det huu0, star_one]; exact isUnit_one
  constructor
  ·
    have h2 : uu.conjTranspose * (L * ptMat w * U) * (sgnM D.R.rS * uu' * sgnM D.R.rS) = L * ptMat w * U := by
      rw [← hZ1]
      rw [show uu.conjTranspose * (Z * sgnM D.R.rS) * (sgnM D.R.rS * uu' * sgnM D.R.rS) =
        uu.conjTranspose * Z * (sgnM D.R.rS * sgnM D.R.rS) * uu' * sgnM D.R.rS by simp only [Matrix.mul_assoc],
        sgnM_sq, Matrix.mul_one, ← hZc]
    refine ⟨?_, U * (sgnM D.R.rS * uu' * sgnM D.R.rS) * U⁻¹, up_mul (up_mul hU (up_sgn huu')) (up_inv hU), ?_⟩
    · rw [ha]; exact lo_mul (lo_mul (lo_inv hL) (lo_conjT huu0)) hL
    · rw [ha]
      calc L⁻¹ * uu.conjTranspose * L * ptMat w * (U * (sgnM D.R.rS * uu' * sgnM D.R.rS) * U⁻¹)
          = L⁻¹ * (uu.conjTranspose * (L * ptMat w * U) * (sgnM D.R.rS * uu' * sgnM D.R.rS)) * U⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = (L⁻¹ * L) * ptMat w * (U * U⁻¹) := by rw [h2]; simp only [Matrix.mul_assoc]
        _ = ptMat w := by rw [hLi, hUi, Matrix.one_mul, Matrix.mul_one]
  · have hPm : Pm L (a : MatR D) = uu := by
      rw [Pm, ha]
      have : L * (L⁻¹ * uu.conjTranspose * L) * L⁻¹ = uu.conjTranspose := by
        calc L * (L⁻¹ * uu.conjTranspose * L) * L⁻¹ = (L * L⁻¹) * uu.conjTranspose * (L * L⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = uu.conjTranspose := by rw [hLL, Matrix.one_mul, Matrix.mul_one]
      rw [this, Matrix.conjTranspose_conjTranspose]
    have hainv : (a : MatR D)⁻¹ = L⁻¹ * (uu.conjTranspose)⁻¹ * L := by
      rw [ha]
      refine Matrix.inv_eq_left_inv ?_
      calc L⁻¹ * (uu.conjTranspose)⁻¹ * L * (L⁻¹ * uu.conjTranspose * L)
          = L⁻¹ * ((uu.conjTranspose)⁻¹ * ((L * L⁻¹) * uu.conjTranspose)) * L := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hLL, Matrix.one_mul, Matrix.nonsing_inv_mul _ huH, Matrix.mul_one, hLi]
    have hP'm : P'm F0 F'.fl L (a : MatR D) = uu' := by
      rw [P'm, hainv]
      have e1 : L * (L⁻¹ * (uu.conjTranspose)⁻¹ * L) * L⁻¹ = (uu.conjTranspose)⁻¹ := by
        calc L * (L⁻¹ * (uu.conjTranspose)⁻¹ * L) * L⁻¹ = (L * L⁻¹) * (uu.conjTranspose)⁻¹ * (L * L⁻¹) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hLL, Matrix.one_mul, Matrix.mul_one]
      rw [e1]

      calc Z⁻¹ * (uu.conjTranspose)⁻¹ * Z = Z⁻¹ * (uu.conjTranspose)⁻¹ * (uu.conjTranspose * Z * uu') := by
            rw [← hZc]
        _ = Z⁻¹ * ((uu.conjTranspose)⁻¹ * uu.conjTranspose) * Z * uu' := by simp only [Matrix.mul_assoc]
        _ = uu' := by rw [Matrix.nonsing_inv_mul _ huH, Matrix.mul_one, Matrix.nonsing_inv_mul _ hZu, Matrix.one_mul]
    symm
    refine tw_eq_of hLu hZu hGr a s hiso (fun b => ?_) (fun b => ?_) (fun x hx => ?_)
    · rw [hPm]; exact hu0 b
    · rw [hP'm]; exact hu' b
    · refine hf2 x ?_
      rw [Formalism.L2.SG.Pf.mem_orth']
      exact Formalism.L2.SG.Pf.hT_span_left (by rintro _ ⟨i, rfl⟩; exact hx i)
end Formalism.L2.SG.Pf.VolPinAsm
