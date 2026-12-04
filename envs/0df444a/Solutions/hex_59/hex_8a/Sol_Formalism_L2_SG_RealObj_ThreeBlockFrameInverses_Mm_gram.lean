-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.ThreeBlockFrameInverses.Mm_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:37:15.460367+00:00
-- url     : https://prove2.me/submissions/80e9ca00-c981-48a8-bc8d-13d0d0bcd391

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
import Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
import Theorems.hex_e5.hex_3e.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Pl_mul_Em
import Theorems.hex_d2.hex_c3.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_EmT_mul_Pl
import Theorems.hex_1c.hex_b9.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Pl_mul_Pl
import Theorems.hex_ae.hex_44.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Pl_conjT
import Theorems.hex_a6.hex_99.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Em_conjT
import Theorems.hex_3b.hex_3a.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_EmT_conjT
import Theorems.hex_e0.hex_ad.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_EmT_mul_Em
import Theorems.hex_a5.hex_05.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Em_mul_EmT
import Theorems.hex_73.hex_f0.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Pbar_mul_Pl
import Theorems.hex_fa.hex_53.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_Pl_mul_PT
import Theorems.hex_e2.hex_b1.Thm_Formalism_L2_SG_RealObj_ThreeBlockFrameInverses_det_Pbar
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
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
variable {r : ℕ}
variable {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
namespace Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
theorem _root_.solution (hP : Formalism.MainNotions.S.IsLoUni P) {t : ℂ} (ht : t ≠ 0) (hts : star t = t) :
    (Mm t P)ᴴ * Gm t * Mm t P = Gm t := by
  have hPT : (Pᵀ)ᴴ = P.map star := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hPbH : (P.map star)ᴴ = Pᵀ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  have hti : star t⁻¹ = t⁻¹ := by simp [hts]
  have hc2 : star (-(2 * t)⁻¹) = -(2 * t)⁻¹ := by simp [hts]
  have hdetU : IsUnit (P.map star).det := by
    rw [det_Pbar hP]
    exact isUnit_one
  have hPR : P.map star * Rm P = Em r := by
    unfold Rm
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdetU, Matrix.one_mul]
  have hC : (Cm P)ᴴ = Cm P := by
    unfold Cm
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Pl_conjT,
      Matrix.mul_assoc]
  have hPlX : Pl r * Xm t P = t⁻¹ • (Pl r * Rm P) := by
    unfold Xm
    rw [Matrix.mul_add, ← Matrix.mul_assoc, Pl_mul_Em, Matrix.zero_mul, zero_add, Matrix.mul_smul,
      ← Matrix.mul_assoc, Pl_mul_Pl]
  have hEX : (Em r)ᵀ * Xm t P = isotropicCorrectionMatrix t P := by
    unfold Xm
    rw [Matrix.mul_add, ← Matrix.mul_assoc, EmT_mul_Em, Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      EmT_mul_Pl, Matrix.zero_mul, smul_zero, add_zero]
  have hF7 : ((Em r)ᵀ * P.map star * Em r) * Ym P = 1 := by
    unfold Ym
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (Em r), Em_mul_EmT, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, hPR, ← Matrix.mul_assoc (P.map star) (Pl r), Pbar_mul_Pl hP, Matrix.mul_sub, EmT_mul_Em,
      ← Matrix.mul_assoc, EmT_mul_Pl, Matrix.zero_mul, sub_zero]
  have hXPR : (Xm t P)ᴴ * (Pl r * Rm P) = t⁻¹ • Cm P := by
    have h1 : (Rm P)ᴴ * Pl r * Xm t P = t⁻¹ • Cm P := by
      unfold Cm
      rw [Matrix.mul_assoc, hPlX, Matrix.mul_smul, ← Matrix.mul_assoc]
    have h2 := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Pl_conjT, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, hC, hti] at h2
    exact h2
  have ha : (Xm t P)ᴴ * (t • Pl r) * Xm t P = t⁻¹ • Cm P := by
    rw [Matrix.mul_assoc, Matrix.smul_mul, hPlX, smul_smul, mul_inv_cancel₀ ht, one_smul, hXPR]
  have hb : (Ym P)ᴴ * (Em r)ᵀ * Xm t P = (Ym P)ᴴ * isotropicCorrectionMatrix t P := by
    rw [Matrix.mul_assoc, hEX]
  have hcc : (Xm t P)ᴴ * Em r * Ym P = (isotropicCorrectionMatrix t P)ᴴ * Ym P := by
    rw [← hEX, Matrix.conjTranspose_mul, EmT_conjT]
  have hYX : (Ym P)ᴴ * isotropicCorrectionMatrix t P = (-(2 * t)⁻¹) • Cm P := by
    unfold isotropicCorrectionMatrix
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul, hF7, Matrix.conjTranspose_one,
      Matrix.one_mul]
  have hXY : (isotropicCorrectionMatrix t P)ᴴ * Ym P = (-(2 * t)⁻¹) • Cm P := by
    have h := congrArg Matrix.conjTranspose hYX
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul, hC, hc2] at h
    exact h
  have h12 : P.map star * (t • Pl r) * Xm t P + P.map star * Em r * Ym P = Em r := by
    have e1 : P.map star * (t • Pl r) * Xm t P = Pl r * Rm P := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hPlX, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ ht, one_smul, ← Matrix.mul_assoc, Pbar_mul_Pl hP]
    have e2 : P.map star * Em r * Ym P = Em r - Pl r * Rm P := by
      unfold Ym
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Em r), Em_mul_EmT, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
        hPR, ← Matrix.mul_assoc, Pbar_mul_Pl hP]
    rw [e1, e2]
    abel
  have hM : (Mm t P)ᴴ = Matrix.fromBlocks (P.map star) 0 (Xm t P)ᴴ (Ym P)ᴴ := by
    unfold Mm
    rw [Matrix.fromBlocks_conjTranspose, hPT, Matrix.conjTranspose_zero]
  rw [hM]
  unfold Gm Mm
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  congr 1
  · rw [Matrix.mul_smul, Matrix.smul_mul, Pbar_mul_Pl hP, Pl_mul_PT hP]
  · have h21 := congrArg Matrix.conjTranspose h12
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hts, Pl_conjT,
      Em_conjT, hPbH, Matrix.mul_assoc] at h21
    rw [Matrix.add_mul]
    simp only [Matrix.mul_assoc]
    exact h21
  · rw [Matrix.add_mul, ha, hb, hcc, hYX, hXY]
    have hz : t⁻¹ + -(2 * t)⁻¹ + -(2 * t)⁻¹ = 0 := by
      field_simp
      ring
    rw [← add_smul, ← add_smul, hz, zero_smul]
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
