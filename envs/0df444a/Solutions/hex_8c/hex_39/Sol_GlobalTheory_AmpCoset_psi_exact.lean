-- Prove2me | solution 1 for GlobalTheory.AmpCoset.psi_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:28:43.125117+00:00
-- url     : https://prove2.me/submissions/ab2a0ad6-ed6f-42f8-afe4-d5605f1a30a3

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_3e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCosetStatement
import Definitions.hex_e6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselAmplitudeIndependentOfQuotientMeasureStatement
import Definitions.hex_b9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoicesStatement
import Definitions.hex_d6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverage
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCharactersAgreeCommonStabiliser
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_5b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsNormSqAmplitudeDoubleCosetInvariant
import Theorems.hex_f2.hex_b6.Thm_GlobalTheory_AmpCoset_exists_blocks
import Theorems.hex_0a.hex_62.Thm_GlobalTheory_AmpCoset_ell_eq
import Theorems.hex_08.hex_5b.Thm_Formalism_BasicNotions_DV_exists_blocks
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_ell_eq
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_56.hex_2d.Thm_Formalism_QuantumDeterminants_N_F
import Theorems.hex_dc.hex_24.Thm_Formalism_QuantumDeterminants_Uof_lower_zero
import Theorems.hex_d8.hex_5d.Thm_Formalism_QuantumDeterminants_Zhat_eq
import Theorems.hex_6b.hex_a2.Thm_GlobalTheory_BesselPsi_psi_character
import Theorems.hex_5e.hex_fc.Thm_GlobalTheory_HL_CharAgree_simple_sum
import Theorems.hex_0d.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_cloud
import Theorems.hex_ab.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_param_node
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_cloud
import Theorems.hex_a3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DecreasingNodeGaps_sign_node
import Theorems.hex_dd.hex_73.Thm_GlobalTheory_SgInf_isUnit_det_of_mem_GG
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_64.hex_cd.Thm_PI_StabPairsW_Zhat_eq
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.param_node
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_cloud
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.DecreasingNodeGaps.sign_node
attribute [local simp] PI.QnWCellW.cN_val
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
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.AmpCoset
variable {k r : ℕ}
namespace GlobalTheory.AmpCoset
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') (c : ℝ) {g : Mat k r}
    (hg : g ∈ GG k r) {p : Point ℂ (r + 1)} (hp : ZhatO k r z z' g = ptMat p) {ρ : Mat k r} (hρ : ρ ∈ Rset k r g) :
    psi k r z c (g * ρ * g⁻¹) = psi k r z' c ρ := by
  obtain ⟨cs, h1, h2⟩ := exists_blocks p.1 p.2.1
  obtain ⟨hm', hs⟩ := (GlobalTheory.BesselPsi.psi_character k r z c hz).2.2.1 _ hρ.2
  have hgu := isUnit_det_of_mem_GG hg
  have hmu := isUnit_det_of_mem_GG hρ.2.1
  set m := g * ρ * g⁻¹ with hm
  have hU : (m⁻¹)ᴴ * Hpk k r * m⁻¹ = Hpk k r := hm'.1
  have e1 : m * g = g * ρ := by rw [hm, Matrix.nonsing_inv_mul_cancel_right _ _ hgu]
  have key : (Uof k r z m⁻¹)ᴴ * Zhat k r z z' g = Zhat k r z z' g * Uof k r z' ρ := by
    rw [Zhat_eq]
    calc (Uof k r z m⁻¹)ᴴ * ((Fm k r z)ᴴ * Hpk k r * g * Fm k r z')
        = (Fm k r z * Uof k r z m⁻¹)ᴴ * Hpk k r * (m⁻¹ * (m * g)) * Fm k r z' := by
          rw [conjTranspose_mul, Matrix.nonsing_inv_mul_cancel_left _ _ hmu]; simp only [Matrix.mul_assoc]
      _ = (Fm k r z)ᴴ * ((m⁻¹)ᴴ * Hpk k r * m⁻¹) * g * (ρ * Fm k r z') := by
          rw [← N_F hz hm', e1, conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, N_F hz' hρ.1]; simp only [Matrix.mul_assoc]
  have main := GlobalTheory.HL.CharAgree.simple_sum (⟨cs, h1.trans p.2.2⟩ : Loc.Pt ℂ (r + 1)) (Zhat k r z z' g)
    (Uof k r z m⁻¹)ᴴ (Uof k r z' ρ) (fun a b => by
      have := congrFun (congrFun hp a) b
      simp only [ZhatO, ptMat] at this
      simp only [Loc.Pt.mat, h2, ← this]
      rw [mul_comm, ← mul_assoc, ← mul_pow]; simp)
    (fun i j h => by rw [conjTranspose_apply, Uof_lower_zero hm' j i h, star_zero])
    (fun i j h => Uof_lower_zero hρ.1 i j h) (fun a b => congrFun (congrFun key a) b)
  simp only [conjTranspose_apply] at main
  rw [← star_sum, ← ell_eq, ← ell_eq] at main
  rw [← star_star (psi k r z c m), ← hs]
  have e2 : ell k r z' ρ = - star (ell k r z m⁻¹) := by rw [main, neg_neg]
  unfold psi
  rw [e2, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp
end GlobalTheory.AmpCoset
