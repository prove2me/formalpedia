-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.NRealize_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:43:40.40897+00:00
-- url     : https://prove2.me/submissions/fd451849-0bb1-4d5d-a473-2a30ded29235

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
import Theorems.hex_19.hex_e2.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_frame_unit
import Theorems.hex_29.hex_c8.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_frame_mul
import Theorems.hex_3c.hex_c0.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_frame_sub
import Theorems.hex_69.hex_99.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_left_inverse_three_blocks
import Theorems.hex_7c.hex_b9.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Gm_mul
import Theorems.hex_59.hex_8a.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Mm_gram
import Theorems.hex_33.hex_f8.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_hJ_swap
import Theorems.hex_35.hex_93.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Phi_mulVec
import Theorems.hex_1a.hex_94.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_PhiJ_mulVec
import Theorems.hex_d3.hex_82.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_gram
import Theorems.hex_4b.hex_33.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Gm_conjT
import Theorems.hex_b9.hex_e9.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Gm_mulVec_inr
import Theorems.hex_c2.hex_49.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_spanLt_mono
import Theorems.hex_61.hex_98.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_lo_sum_mem
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
variable {n r : ℕ}
namespace Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
theorem _root_.solution : RootCoordinateFrames.NRealize := by
  intro n r ε e f z hee hff hef hez hzz P hP
  have hts : star (hJ ε z z) = hJ ε z z := (hJ_swap ε z z).symm
  have hgram := gram ε e f z hee hff hef hez
  have hKΦ : Km ε e f z (hJ ε z z) * Phi e f z = 1 := by
    rw [Km, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Phi e f z).conjTranspose, hgram,
      Gm_mul _ _ (inv_mul_cancel₀ hzz)]
  have hΦJ : (Phi e f z)ᴴ * Formalism.REAL.Jm ε = Gm (hJ ε z z) * Km ε e f z (hJ ε z z) := by
    exact left_inverse_three_blocks (Gm (hJ ε z z)) (Gm (hJ ε z z)⁻¹) _ _ (Gm_mul _ _ (mul_inv_cancel₀ hzz))
  have hSJ : (Sm (Phi e f z) (Km ε e f z (hJ ε z z)) (Mm (hJ ε z z) P))ᴴ * Formalism.REAL.Jm ε *
      Sm (Phi e f z) (Km ε e f z (hJ ε z z)) (Mm (hJ ε z z) P) = Formalism.REAL.Jm ε :=
    frame_unit _ _ _ _ _ (Formalism.REAL.Jm_conjTranspose ε) (Gm_conjT hts) hKΦ hΦJ (Mm_gram hP hzz hts)
  have hSΦ : Sm (Phi e f z) (Km ε e f z (hJ ε z z)) (Mm (hJ ε z z) P) * Phi e f z =
      Phi e f z * Mm (hJ ε z z) P := frame_mul _ _ _ hKΦ
  have hS1 : (Sm (Phi e f z) (Km ε e f z (hJ ε z z)) (Mm (hJ ε z z) P) - 1) * Phi e f z *
      Km ε e f z (hJ ε z z) = Sm (Phi e f z) (Km ε e f z (hJ ε z z)) (Mm (hJ ε z z) P) - 1 :=
    frame_sub _ _ _ hKΦ
  set S := Sm (Phi e f z) (Km ε e f z (hJ ε z z)) (Mm (hJ ε z z) P) with hSdef
  have hl : (Formalism.REAL.Jm ε * Sᴴ * Formalism.REAL.Jm ε) * S = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hSJ, Formalism.REAL.Jm_mul_self]
  have hr : S * (Formalism.REAL.Jm ε * Sᴴ * Formalism.REAL.Jm ε) = 1 := mul_eq_one_comm.mpr hl
  have hfam : ∀ a, S *ᵥ fam e z a = ∑ c, P a c • fam e z c := by
    intro a
    have h1 : fam e z a = Phi e f z *ᵥ Pi.single (Sum.inl a) 1 := by
      rw [Phi_mulVec]; simp [Pi.single_apply]
    rw [h1, mulVec_mulVec, hSΦ, ← mulVec_mulVec, mulVec_single_one, Phi_mulVec]
    simp [Mm, col]
  have hmem : ∀ a : Fin (r + 1), (S - 1) *ᵥ fam e z a ∈ spanLt e a.1 := by
    intro a; rw [sub_mulVec, one_mulVec, hfam]; exact lo_sum_mem hP e z a
  refine ⟨⟨⟨S, Formalism.REAL.Jm ε * Sᴴ * Formalism.REAL.Jm ε, hr, hl⟩, hSJ⟩, ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩, hfam⟩
  · have := hmem (Fin.castSucc a); simpa [fam] using this
  · have := hmem (Fin.last r); simpa [fam] using this
  · show (S - 1) *ᵥ y ∈ spanLt e r
    have hK : (S - 1) *ᵥ y = (S - 1) *ᵥ (Phi e f z *ᵥ (Km ε e f z (hJ ε z z) *ᵥ y)) := by
      rw [mulVec_mulVec, mulVec_mulVec, hS1]
    have hv : ∀ b, (Km ε e f z (hJ ε z z) *ᵥ y) (Sum.inr b) = 0 := by
      intro b
      rw [Km, Matrix.mul_assoc, ← mulVec_mulVec, Gm_mulVec_inr, PhiJ_mulVec]
      simp [fam, hy b]
    rw [hK, Phi_mulVec]
    simp only [hv, zero_smul, Finset.sum_const_zero, add_zero, mulVec_sum, mulVec_smul]
    refine Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ ?_
    exact spanLt_mono e (Fin.is_le c) (hmem c)
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
