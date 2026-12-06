-- Prove2me | solution 1 for GlobalTheory.RadCov.radicalCovolume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:27:12.821212+00:00
-- url     : https://prove2.me/submissions/83b82878-7f10-440f-b055-13d322086c02

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeLeProdLayersUnipotentStatement
import Definitions.hex_3c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTraceOne
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_32.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualFlagOfSaturatedIsotropicFlagStatement
import Definitions.hex_6f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagPieceHeightsStatement
import Definitions.hex_00.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagAtComplexEmbeddingStatement
import Definitions.hex_2f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexFlagAtEmbeddingFrameFinrankAndLowersStatement
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalEqLoweringStatement
import Definitions.hex_b8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankMatricesLoweringFiltrationByEqSuccAddStatement
import Definitions.hex_ab.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBlockFrameOfComplexFlagStatement
import Definitions.hex_74.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltrationStatement
import Definitions.hex_c1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealComplexSpanOrthonormalSkewFamilyStatement
import Definitions.hex_80.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryLayerCoordsToBlocksStatement
import Definitions.hex_ee.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumePiLatticeUnitaryCoordinatesStatement
import Definitions.hex_6d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HomLatticeCovolumeEmbeddingFamilyStatement
import Definitions.hex_f0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBiorthogonalFrameOfSaturatedFlagStatement
import Definitions.hex_cd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BiorthogonalBlockFramesTriangularStatement
import Definitions.hex_7a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalBlockFrameLocalSplitStatement
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrameStatement
import Definitions.hex_c1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewIntegerNormCoprimePrimeStatement
import Definitions.hex_af.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjStableLatticeRealImagCovolumeLeStatement
import Definitions.hex_e9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZlatticeCovolumeEqOfCoprimeScalarsStatement
import Definitions.hex_56.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryLeadingTermOfSkewLayerStatement
import Definitions.hex_77.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdjointMemAndExistsIntegralPointStatement
import Definitions.hex_3c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralPointsAlgebraSubgroupStatement
import Definitions.hex_c4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddingsMatchInfinitePlacesAutInstanceStatement
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentDimEqSumPairsStatement
import Definitions.hex_21.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLayerHeightQuotientsEqSqStatement
import Definitions.hex_38.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalIntegralPointsCovolume
import Theorems.hex_cd.hex_d1.Thm_GlobalTheory_RadCov_real_domain
import Theorems.hex_c9.hex_4f.Thm_GlobalTheory_RadCov_layer_covolume
import Theorems.hex_7b.hex_d7.Thm_GlobalTheory_RadCov_exists_deg
import Theorems.hex_a0.hex_7f.Thm_GlobalTheory_RadCov_covol_mono_left
import Theorems.hex_52.hex_e2.Thm_GlobalTheory_RadCov_adj_frame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_90.hex_f9.Thm_GlobalTheory_AdaptedExists_J_herm
import Theorems.hex_34.hex_b0.Thm_GlobalTheory_Count_FrameMajorant_frames_give_majorants
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_39.hex_c2.Thm_GlobalTheory_PointEquivariance_frm_det
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_4d.hex_80.Thm_GlobalTheory_RadCov_lowers_adj
import Theorems.hex_31.hex_af.Thm_GlobalTheory_RadCov_lowers_anti
import Theorems.hex_4f.hex_c2.Thm_GlobalTheory_RadCov_lowers_eq_bot
import Theorems.hex_9d.hex_96.Thm_GlobalTheory_RadCov_lowers_mul_zero
import Theorems.hex_41.hex_17.Thm_GlobalTheory_RadCov_lowers_succ_le
import Theorems.hex_de.hex_c6.Thm_GlobalTheory_T_adjoint_mem_and_exists_integral_point
import Theorems.hex_b2.hex_99.Thm_GlobalTheory_T_complexFlagAtEmbeddingFrame_finrank_and_lowers
import Theorems.hex_50.hex_f0.Thm_GlobalTheory_T_covolume_le_prod_layers_unipotent
import Theorems.hex_f6.hex_bd.Thm_GlobalTheory_T_embeddingsMatchInfinitePlaces_autInstance
import Theorems.hex_bf.hex_b7.Thm_GlobalTheory_T_exists_biorthogonal_frame_of_saturated_flag
import Theorems.hex_ea.hex_da.Thm_GlobalTheory_T_exists_integral_points_algebra_subgroup
import Theorems.hex_7c.hex_b9.Thm_GlobalTheory_T_exists_orthonormal_block_frame_of_complex_flag
import Theorems.hex_4a.hex_43.Thm_GlobalTheory_T_exists_selfDual_flag_of_saturated_isotropic_flag
import Theorems.hex_7a.hex_1a.Thm_GlobalTheory_T_exists_skew_orthonormal_basis_adapted_filtration
import Theorems.hex_b1.hex_d7.Thm_GlobalTheory_T_exists_unitary_leading_term_of_skew_layer
import Theorems.hex_fb.hex_da.Thm_GlobalTheory_T_finrank_matricesLoweringFiltrationBy_eq_succ_add
import Theorems.hex_28.hex_96.Thm_GlobalTheory_T_isotropicFlagUnipotentDim_eq_sum_pairs
import Theorems.hex_7b.hex_c0.Thm_GlobalTheory_T_isotropicFlagUnipotentRadical_eq_lowering
import Theorems.hex_c6.hex_6c.Thm_GlobalTheory_T_prod_layer_height_quotients_eq_sq
import Theorems.hex_e7.hex_43.Thm_GlobalTheory_T_real_complex_span_orthonormal_skew_family
import Theorems.hex_1c.hex_a0.Thm_GlobalTheory_T_selfDualHermitianFlag_piece_heights
import Theorems.hex_db.hex_53.Thm_GlobalTheory_T_selfDual_hermitianFlag_at_complex_embedding
import Theorems.hex_2e.hex_f2.Thm_GlobalTheory_TraceOnto_exists_trace_one
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.mem_prodLpLattice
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.RadCov
namespace GlobalTheory.RadCov
theorem _root_.solution : RadicalCovolume := by
  classical
  intro I xf a j hj S hS ν _ hν
  obtain ⟨F, r, hF, hFm, hFS, hr, hrj, hra, hr0⟩ := GlobalTheory.T.exists_selfDual_flag_of_saturated_isotropic_flag I xf a j S hS
  obtain ⟨hτ, hha, hh1⟩ := GlobalTheory.T.selfDualHermitianFlag_piece_heights I xf a j hj S hS F hF hFm hFS
  obtain ⟨-, hfg, hsp, -, -⟩ := GlobalTheory.PointLattice.lamX_selfDual I (1, xf)
  obtain ⟨htc, hf1, hf2, -, -⟩ := GlobalTheory.Count.FrameMajorant.frames_give_majorants I (1, xf)
  obtain ⟨hadjL, helt⟩ := GlobalTheory.T.adjoint_mem_and_exists_integral_point I xf
  have hX := GlobalTheory.T.embeddingsMatchInfinitePlaces_autInstance I xf
  have hJ : I.Jᴴ = I.J := I.J_herm
  have hφ := fun v => I.cm.cmUnram.2.1 (I.φ v)
  set m := 2 * a + 1 with hm
  rw [← hFm] at hfg hsp hadjL helt
  set W : InfinitePlace I.F → ℕ → Submodule ℂ (Fin I.n → ℂ) := fun v => locFlag (I.φ v) (I.P v) F with hWdef
  have hW : ∀ v, IsDualFlag (Formalism.REAL.Jm (I.ε v)) (W v) m ∧ W v m = ⊤ := fun v => GlobalTheory.T.selfDual_hermitianFlag_at_complex_embedding I.E I.n m I.J (I.φ v) (I.P v) (I.ε v) F (hφ v) (I.P_unit v) (I.P_spec v) hF hsp
  have hWr := fun v => GlobalTheory.T.complexFlagAtEmbeddingFrame_finrank_and_lowers I.E I.n (I.φ v) (I.P v) F (I.P_unit v)
  have hN : ∀ v, flagN (I.ε v) (flagAt I S v) = {g | uMat g - 1 ∈ lowers (W v) 0} := fun v =>
    GlobalTheory.T.isotropicFlagUnipotentRadical_eq_lowering I.n a (I.ε v) (W v) _ (hW v).1 (hW v).2 fun i => by
      simp only [hWdef, locFlag, flagAt, hFS]
  choose U hU hUW using fun v => GlobalTheory.T.exists_orthonormal_block_frame_of_complex_flag I.n m (W v) r (hW v).1.1 (hW v).1.2.1
    (fun b hb => ((hW v).1.2.2.1 b hb).trans (hW v).2) (fun b => by
      rw [hWdef, (hWr v).1, (hWr v).1, hr])
  obtain ⟨deg, hdeg⟩ := exists_deg m (fun c => ∑ b ∈ Finset.range m, r b * r (b + c + 1))
    (fun c hc => Finset.sum_eq_zero fun b _ => by rw [hr0 (b + c + 1) (by omega), mul_zero])
    (dimN I.n j) (GlobalTheory.T.isotropicFlagUnipotentDim_eq_sum_pairs I.n a j r hrj hra hr0)
  have hbot : ∀ v, lowers (W v) m = ⊥ := fun v =>
    lowers_eq_bot (hW v).1.2.1 (hW v).1.2.2.1 (by rw [(hW v).2]; simp)
  have hadj : ∀ v c, ∀ X ∈ lowers (W v) c,
      Formalism.REAL.Jm (I.ε v) * Xᴴ * Formalism.REAL.Jm (I.ε v) ∈ lowers (W v) c := fun v c X hX =>
    lowers_adj (Formalism.REAL.Jm_conjTranspose _) (hW v).1 hX
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Formalism.REAL.Jm_mul_self, Matrix.one_mul])
      (fun y _ => by rw [(hW v).2]; trivial)
  choose B hB hBG hBs using fun v => GlobalTheory.T.exists_skew_orthonormal_basis_adapted_filtration I.n (dimN I.n j) m (I.ε v) (lowers (W v)) deg
    (lowers_succ_le (hW v).1.1) (hbot v) (hadj v) (fun c => by
      rw [hdeg, GlobalTheory.T.finrank_matricesLoweringFiltrationBy_eq_succ_add I.n m (W v) r (U v) (hU v) (hUW v) c])
  have hreal := fun v s => GlobalTheory.T.real_complex_span_orthonormal_skew_family I.n _ (I.ε v) (B v) s (hB v) (hBG v)
  have hle : ∀ b, F b ≤ F m := fun b => by
    rcases le_total b m with h | h
    · exact hF.1 h
    · exact (hF.2.2.1 b h).le
  obtain ⟨T, T', Λ, hT, hΛ, hFT⟩ := GlobalTheory.T.exists_biorthogonal_frame_of_saturated_flag I.E I.n m F r hF.1 hF.2.1 hF.2.2.1 ⟨hfg, hsp⟩
    (fun b y hy hyb => by
      by_cases hb : m ≤ b
      · rwa [hF.2.2.1 b hb]
      have e : b = m - (m - b) := by omega
      rw [e, hF.2.2.2 _ (by omega)]
      refine ⟨hy, fun x hx => ?_⟩
      clear hy
      induction hyb using Submodule.span_induction with
      | mem z hz => exact ((hF.2.2.2 (m - b) (by omega) z).1 (e ▸ hz)).2 x hx
      | zero => simp
      | add z z' _ _ h1 h2 => rw [Matrix.mulVec_add, dotProduct_add, h1, h2, add_zero]
      | smul c z _ h1 => rw [Matrix.mulVec_smul, dotProduct_smul, h1, smul_zero]) hr
  have hkeep : ∀ c, ∀ Y ∈ lowers F c, ∀ y ∈ F m, Y *ᵥ y ∈ F m := fun c Y hY y hy =>
    hY m y (by rwa [hF.2.2.1 _ (by omega)])
  have hadjF : ∀ c, ∀ Y ∈ lowers F c, I.J⁻¹ * Yᴴ * I.J ∈ lowers F c := fun c Y hY =>
    lowers_adj hJ hF hY
      (by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ I.J_det.isUnit])
      (hadjL Y (hkeep c Y hY))
  obtain ⟨Γ, hΓ⟩ := GlobalTheory.T.exists_integral_points_algebra_subgroup I xf (fun v => lowers (W v) 0)
    (fun v X hX Y hY => lowers_succ_le (hW v).1.1 0 (lowers_mul_zero hX hY).1) (fun v => hadj v 0)
  have hΓ' : ∀ g, g ∈ Γ ↔ g ∈ latGroup I xf ∧ ∀ v, uMat (g v) - 1 ∈ lowers (W v) 0 := fun g => by
    rw [← SetLike.mem_coe, hΓ]; rfl
  obtain ⟨w, hw⟩ := GlobalTheory.TraceOnto.exists_trace_one I.E I.cm.cmUnram

  have hlayer : ∀ c : ℕ, ∃ D : Set (InfinitePlace I.F → {i : Fin (dimN I.n j) // deg i = c} → ℝ),
      MeasurableSet D ∧ (∀ x : InfinitePlace I.F → {i : Fin (dimN I.n j) // deg i = c} → ℝ,
        ∃ γ ∈ Γ, (∀ v, uMat (γ v) - 1 ∈ (lowers (W v) c).restrictScalars ℝ) ∧
        (fun v (i : {i : Fin (dimN I.n j) // deg i = c}) =>
          (((uMat (γ v) - 1) * (B v i.1)ᴴ).trace).re + x v i) ∈ D) ∧
      volume D ≤ ENNReal.ofReal (Real.sqrt (2 ^ (I.f * ∑ b ∈ Finset.range m, r b * r (b + c + 1)) *
        ∏ b ∈ Finset.range m, Formalism.HermitianLatticesTheory.vInv I.E ^ (I.f * (r b * r (b + c + 1))) *
          (pieceHt (frm I (1, xf)) F b ^ r (b + c + 1) / pieceHt (frm I (1, xf)) F (b + c + 1) ^ r b))) := by
    intro c
    let crd : Matrix (Fin I.n) (Fin I.n) I.E →+
        (InfinitePlace I.F → {i : Fin (dimN I.n j) // deg i = c} → ℂ) :=
      { toFun := fun Y v i => ((I.P v)⁻¹ * Y.map (I.φ v) * I.P v * (B v i.1)ᴴ).trace
        map_zero' := by funext v i; simp
        map_add' := fun Y Y' => by
          funext v i
          simp [Matrix.map_add, Matrix.mul_add, Matrix.add_mul] }
    have c0 : ∀ Y v i, crd Y v i = ((I.P v)⁻¹ * Y.map (I.φ v) * I.P v * (B v i.1)ᴴ).trace :=
      fun _ _ _ => rfl
    have c1 : ∀ (x : 𝓞 I.E) Y v i, crd (x • Y) v i = I.φ v (x : I.E) * crd Y v i := by
      intro x Y v i
      have : (x • Y).map (I.φ v) = I.φ v (x : I.E) • Y.map (I.φ v) := by
        ext p q; simp [Algebra.smul_def]
      rw [c0, c0, this, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have c2 : ∀ Y v i, crd (I.J⁻¹ * Yᴴ * I.J) v i = -starRingEnd ℂ (crd Y v i) := by
      intro Y v i
      rw [c0, c0, adj_frame I.J_det (hφ v) (I.P_unit v) (I.P_spec v), (hreal v ∅).2.2]
    have c3 : ∀ Y ∈ lowers F (c + 1), crd Y = 0 := by
      intro Y hY
      funext v i
      refine (hreal v {i | c + 1 ≤ deg i}).2.1 _ ?_ _ (by simp [i.2])
      rw [← hBs]
      exact (hWr v).2 _ Y hY
    let L : Submodule ℤ (InfinitePlace I.F → {i : Fin (dimN I.n j) // deg i = c} → ℂ) :=
      ((lowers F c).toAddSubgroup.map crd).toIntSubmodule
    have hL : ∀ z, z ∈ L ↔ ∃ Y ∈ lowers F c, crd Y = z := fun z => Iff.rfl
    obtain ⟨dL, lL, hcov⟩ := layer_covolume I.E htc _ I.n m _ I.φ I.P _ hX I.P_unit F r T T' Λ hT hΛ hFT
      U hU hUW B deg hB hBs c L (fun z => by
        rw [hL]
        refine exists_congr fun Y => and_congr_right fun _ => ?_
        exact ⟨fun h v i => by rw [← h]; rfl, fun h => funext fun v => funext fun i => (h v i).symm⟩)
    obtain ⟨D, hD1, hD2, hD3⟩ := real_domain I.E I.cm.cmUnram _ _ I.φ hX.1 L
      (fun x z hz => by
        obtain ⟨Y, hY, rfl⟩ := (hL z).1 hz
        exact (hL _).2 ⟨x • Y, Submodule.smul_mem _ _ hY, funext fun v => funext fun i => c1 x Y v i⟩)
      (fun z hz => by
        obtain ⟨Y, hY, rfl⟩ := (hL z).1 hz
        refine (hL _).2 ⟨_, neg_mem (hadjF c Y hY), funext fun v => funext fun i => ?_⟩
        rw [map_neg, Pi.neg_apply, Pi.neg_apply, c2, neg_neg])
    refine ⟨D, hD1, fun x => ?_, ?_⟩
    · obtain ⟨y, hy, hyD⟩ := hD2 x
      obtain ⟨Y, hY, hYy⟩ := (hL _).1 hy
      have hY' : w • Y ∈ lowers F c := Submodule.smul_mem _ _ hY
      have hX' := sub_mem hY' (hadjF c _ hY')
      obtain ⟨Z, hZ, hU'⟩ := GlobalTheory.T.exists_unitary_leading_term_of_skew_layer (𝓞 I.E) I.E I.n m I.J (lowers F) w hJ I.J_det hw
        (lowers_succ_le hF.1) (lowers_eq_bot hF.2.1 hF.2.2.1 hsp)
        (fun c X hX Y hY => lowers_mul_zero hX hY) hadjF c _ hX' (by
          have hu := I.J_det.isUnit
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_nonsing_inv, hJ, Matrix.conjTranspose_conjTranspose, Matrix.mul_sub,
            Matrix.sub_mul, neg_sub]
          simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu,
            Matrix.nonsing_inv_mul _ hu, Matrix.mul_one])
      have hcX : crd (w • Y - I.J⁻¹ * (w • Y)ᴴ * I.J) = fun v i => (y v i : ℂ) := by
        funext v i
        have h1 := congrArg (I.φ v) hw
        rw [map_add, hφ, map_one] at h1
        rw [map_sub, Pi.sub_apply, Pi.sub_apply, c2, c1, hYy, map_mul, Complex.conj_ofReal]
        linear_combination (y v i : ℂ) * h1
      generalize w • Y - I.J⁻¹ * (w • Y)ᴴ * I.J = X at hX' hU' hcX
      have hXZ : X + Z ∈ lowers F c := add_mem hX' (lowers_succ_le hF.1 c hZ)
      obtain ⟨g, hg, hgm⟩ := helt _ hU' (fun y hy => by
        rw [add_assoc, Matrix.add_mulVec, Matrix.one_mulVec]
        exact add_mem hy (hkeep c _ hXZ y hy))
      have hg1 : ∀ v, uMat (g v) - 1 = (I.P v)⁻¹ * (X + Z).map (I.φ v) * I.P v := by
        intro v
        rw [hgm, add_assoc, Matrix.map_add _ (map_add _), Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (I.P_unit v)), add_sub_cancel_left]
      have hg2 : ∀ v, uMat (g v) - 1 ∈ lowers (W v) c := fun v => by
        rw [hg1]; exact (hWr v).2 _ _ hXZ
      refine ⟨g, (hΓ' g).2 ⟨hg, fun v => lowers_anti (hW v).1.1 (Nat.zero_le c) (hg2 v)⟩, hg2, ?_⟩
      convert hyD using 1
      funext v i
      rw [hg1, ← c0, map_add, c3 Z hZ, add_zero, hcX]
      simp
    · rw [hcov, hf2, hdeg, show Formalism.HermitianLatticesTheory.fDeg I.E = I.f from hf1] at hD3
      exact hD3
  choose D hD1 hD2 hD3 using hlayer
  have hnil := GlobalTheory.T.covolume_le_prod_layers_unipotent _ I.n (dimN I.n j) m I.ε (fun v c => (lowers (W v) c).restrictScalars ℝ) B deg
    (fun v c => lowers_succ_le (hW v).1.1 c) (fun v => by rw [hbot]; rfl)
    (fun v c X hX Y hY => lowers_mul_zero hX hY) hadj
    (fun v i k => by rw [hB]; split_ifs <;> simp)
    (fun v c X => by
      rw [← (hreal v _).1, ← hBs]; rfl) ν (fun v => by have := hν v; rwa [hN] at this) Γ D
    (fun γ hγ => ((hΓ' γ).1 hγ).2) hD1 hD2
  simp only [hN]
  refine le_trans (le_trans (covol_mono_left (fun g hg => ?_) _ _) hnil) ?_
  · obtain ⟨⟨γ, h1, h2, h3⟩, h4⟩ := (hΓ' g).1 hg
    exact ⟨γ, h1, h2, h3, h4⟩
  refine (Finset.prod_le_prod' fun c _ => hD3 c).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_prod_of_nonneg fun c _ => Real.sqrt_nonneg _]
  congr 1
  have hv : 0 < Formalism.HermitianLatticesTheory.vInv I.E := by
    have : 0 < |(discr I.E : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero I.E)
    unfold Formalism.HermitianLatticesTheory.vInv
    positivity
  have hpos : ∀ b, 0 < pieceHt (frm I (1, xf)) F b := fun b => by
    have h := fun b => (Formalism.HN.plLat _ _ _ (bas I) (frm I (1, xf))
      (GlobalTheory.PointEquivariance.frm_det I (1, xf)) (F b) (Submodule.FG.of_le hfg (hle b))).2.2
    exact div_pos (h _) (h _)
  have hlp : 0 ≤ layerProd I.n I.f j
      (fun i => Formalism.HN.sizeQ (bas I) (frm I (1, xf)) (S i.succ) (S i.castSucc)) id := by
    have := fun i => (hτ i).1
    unfold layerProd
    refine mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun k _ => ?_)
      (Finset.prod_nonneg fun i _ => ?_)
    · have h1 := this i; have h2 := this k
      simp only [id]
      positivity
    · have := this i
      simp only [id]
      positivity
  rw [← Real.sqrt_prod _ (fun c _ => by
    have := hpos
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun b _ =>
      mul_nonneg (by positivity) (div_pos (pow_pos (hpos _) _) (pow_pos (hpos _) _)).le))]
  simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  rw [← GlobalTheory.T.isotropicFlagUnipotentDim_eq_sum_pairs I.n a j r hrj hra hr0, GlobalTheory.T.prod_layer_height_quotients_eq_sq I.n I.f a j r _ _ hrj hra hr0 hτ hha hh1, ← mul_assoc,
    ← mul_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq hlp, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  congr 2
  push_cast
  ring
end GlobalTheory.RadCov
