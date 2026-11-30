-- Prove2me | solution 1 for GlobalTheory.VolumeUnfolding.unfoldAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:02:10.395559+00:00
-- url     : https://prove2.me/submissions/55e37588-2cff-4d18-aeb3-5d7a39ee2750

import Mathlib
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InvariantRadonFibre
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FundamentalDomainNeZero
import Definitions.hex_5b.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_FrameTransport
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_a9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCMFamHost
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LintegralTsumOrbitUnfoldStatement
import Definitions.hex_6d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBruhatFunctionOfClosedEmbeddingStatement
import Definitions.hex_05.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunctionStatement
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnfoldingKernelLevelSubgroupBruhatStatement
import Definitions.hex_39.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsAdelicUnitaryComplementRangeStabiliserStatement
import Definitions.hex_6f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinPartInvSmulMemLatHatIffStabMulLevelStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatHatStabiliserIffComplementFrameRelStatement
import Definitions.hex_33.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClosedEmbeddingOfIsStabilizerEmbeddingUpqStatement
import Definitions.hex_92.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsComplementFrameCompatibleStabilizerEmbeddiStatement
import Definitions.hex_34.hex_13.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMeasurableRealOrbitMapOfAdelicOrbitStatement
import Definitions.hex_11.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalVectorsSameLengthOneUnitaryOrbitStatement
import Definitions.hex_0c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormAndSelfDualLatticeInFrameCoordsStatement
import Definitions.hex_c0.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MapRestrictLatticeStabiliserMeasureEqCompactDualStatement
import Definitions.hex_b5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryUnfoldingVolumeVectorStabilizer
import Theorems.hex_9f.hex_53.Thm_GlobalTheory_VolumeUnfolding_exists_perp_matrix
import Theorems.hex_7f.hex_06.Thm_GlobalTheory_VolumeUnfolding_perp_matrix_map
import Theorems.hex_ed.hex_e2.Thm_GlobalTheory_VolumeUnfolding_infMat_fix
import Theorems.hex_b1.hex_42.Thm_GlobalTheory_VolumeUnfolding_infMat_frame
import Theorems.hex_cd.hex_86.Thm_GlobalTheory_VolumeUnfolding_rational_orbit
import Theorems.hex_65.hex_5a.Thm_GlobalTheory_VolumeUnfolding_unramified_host
import Theorems.hex_c9.hex_12.Thm_Formalism_BasicNotions_sig_sum
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d2.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_borelHA
import Theorems.hex_1c.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_countableGamma
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f6.hex_45.Thm_GlobalTheory_AdelicUnitaryTop_lcsc_adelicUnitary
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_83.hex_f3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InfiniteCoordinateUnfold_IsStabEmb_inv_mul_fix
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_18.hex_f6.Thm_GlobalTheory_Mem_VolExists_isCMExt
import Theorems.hex_e0.hex_f4.Thm_GlobalTheory_Mem_VolExists_isHermND
import Theorems.hex_d9.hex_f5.Thm_GlobalTheory_Mem_VolExists_isOpen_stab
import Theorems.hex_7b.hex_58.Thm_GlobalTheory_Mem_Vol_isCMFam_host
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_QuotDiscrete_isInvInvariant_of_isMulRightInvariant
import Theorems.hex_0d.hex_af.Thm_GlobalTheory_T_exists_adelic_unitary_complement_range_stabiliser
import Theorems.hex_1f.hex_b4.Thm_GlobalTheory_T_exists_bruhatFunction_of_closedEmbedding
import Theorems.hex_21.hex_19.Thm_GlobalTheory_T_exists_complement_frame_compatible_stabilizerEmbedding
import Theorems.hex_2b.hex_b4.Thm_GlobalTheory_T_exists_isQuotientMeasure_of_bruhat
import Theorems.hex_65.hex_f6.Thm_GlobalTheory_T_exists_measurable_realOrbitMap_of_adelicOrbit
import Theorems.hex_a7.hex_c7.Thm_GlobalTheory_T_exists_unfoldingKernel_levelSubgroup_bruhat_alt
import Theorems.hex_db.hex_58.Thm_GlobalTheory_T_finPart_inv_smul_mem_latHat_iff_stab_mul_level
import Theorems.hex_2d.hex_db.Thm_GlobalTheory_T_hermitian_form_and_selfDual_lattice_in_frame_coords
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_T_isClosedEmbedding_of_isStabilizerEmbeddingUpq
import Theorems.hex_77.hex_c2.Thm_GlobalTheory_T_latHat_stabiliser_iff_complement_frameRel
import Theorems.hex_fc.hex_f9.Thm_GlobalTheory_T_lintegral_tsum_orbit_unfold_alt
import Theorems.hex_e0.hex_d0.Thm_GlobalTheory_T_map_restrict_latticeStabiliser_measure_eq_compactDual
import Theorems.hex_6b.hex_2d.Thm_GlobalTheory_UnfoldingCompare_emb_star
import Theorems.hex_06.hex_d4.Thm_GlobalTheory_UnfoldingCompare_exists_stab_hom
import Theorems.hex_c7.hex_37.Thm_GlobalTheory_UnfoldingCompare_norm_coords
import Theorems.hex_dd.hex_f1.Thm_GlobalTheory_UpqUnimodular_isMulRightInvariant_of_isHaarMeasure
import Theorems.hex_74.hex_41.Thm_GlobalTheory_VolPairExists_conj_frame
import Theorems.hex_32.hex_48.Thm_GlobalTheory_VolPairExists_exists_frame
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
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open NumberField MeasureTheory Matrix Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers GlobalTheory.Mem.Vol GlobalTheory.Mem.VolExists
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.VolumeUnfolding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolumeUnfolding
theorem _root_.solution (hT : StabTransitive) (D : D7) (W W' : HSpace D.host.E) (P Q P' Q' : ℕ)
    (hc : P' + Q' + 1 = P + Q) (hs : W.SigOK) (hPQ : ∀ τ, W.sig τ = (P, Q)) (hs' : W'.SigOK)
    (hPQ' : ∀ τ, W'.sig τ = (P', Q')) (β : D.host.F) (hβ : β = 1 ∨ β = -1) (x : W.V)
    (hx : W.hT x x = algebraMap _ _ β) (hxL : x ∈ W.L0) (ι : W'.V →ₗ[D.host.E] W.V)
    (hι : HSpace.IsIsomEmb W' W ι) (hr : LinearMap.range ι = LinearMap.ker (W.hT x))
    (hL : ∀ y, y ∈ W'.L0 ↔ ι y ∈ W.L0) : UnfoldAt D W W' P Q P' Q' (algebraMap _ _ β) x := by
  intro μ μ' 𝓕 𝓕' hμ hμ' h𝓕 h𝓕' _ _
  have hcm := isCMExt D.sp.cm
  have hJ := isHermND D.sp.cm W
  have hJ' := isHermND D.sp.cm W'
  have hτ : IsCMFam (embOf D) := GlobalTheory.Mem.Vol.isCMFam_host D.R D.host _ D.eTau
  have hβ0 : algebraMap D.host.F D.host.E β ≠ 0 := by rcases hβ with rfl | rfl <;> simp
  obtain ⟨τ₀⟩ : Nonempty (D.host.E →+* ℂ) := inferInstance
  have hM : W.rank = P + Q := by have := sig_sum W hs τ₀; rw [hPQ] at this; exact this.symm
  have hM' : W'.rank = P' + Q' := by have := sig_sum W' hs' τ₀; rw [hPQ'] at this; exact this.symm
  have hMM : W'.rank + 1 = W.rank := by omega
  obtain ⟨hd, L, hLs, hLc⟩ := GlobalTheory.T.hermitian_form_and_selfDual_lattice_in_frame_coords _ _ D.sp.cm W
  obtain ⟨-, L', hLs', hLc'⟩ := GlobalTheory.T.hermitian_form_and_selfDual_lattice_in_frame_coords _ _ D.sp.cm W'
  obtain ⟨B, hB, hBx, hBL⟩ := exists_perp_matrix D.sp.cm W W' ι x hι hr hL
  have hxx : hE D.sp.cm.sig W.gram (coordTup W x 0) (coordTup W x 0) = algebraMap _ _ β := (hd x x).trans hx
  have hx0 : hE D.sp.cm.sig W.gram (coordTup W x 0) (coordTup W x 0) ≠ 0 := hxx ▸ hβ0
  have hxL' : coordTup W x 0 ∈ L := by
    rw [← SetLike.mem_coe, hLc]
    change ∑ i, W.frame.repr x i • W.frame i ∈ W.L0
    rwa [W.frame.sum_repr]
  refine ⟨hμ.2.1, fun θ hθ => ⟨(hμ.2.2 θ hθ).1, fun A hA => ?_⟩⟩
  have hAx : ∀ ρ, star (A ρ *ᵥ fun i => embOf D ρ (coordTup W x 0 i)) ⬝ᵥ Formalism.UG.Jpq P Q *ᵥ
      (A ρ *ᵥ fun i => embOf D ρ (coordTup W x 0 i)) ≠ 0 := fun ρ h0 => by
    have := (GlobalTheory.UnfoldingCompare.norm_coords W (embOf D ρ) (GlobalTheory.UnfoldingCompare.emb_star D _) (A ρ) (hA ρ) x).symm.trans h0
    rw [hx] at this
    exact hβ0 ((map_eq_zero _).1 this)
  have hBτ := fun ρ => perp_matrix_map hcm hJ hB hBx (embOf D ρ)
  refine ⟨?_, fun j hj => ?_⟩
  · have key : ∀ ρ, ∃ j : UpqT P' Q' →* UpqT P Q,
        IsStabEmb (A ρ *ᵥ fun i => embOf D ρ (coordTup W x 0 i)) j := fun ρ => by
      have h1 := hs' (embOf D ρ)
      rw [hPQ'] at h1
      obtain ⟨A', N', hA', -, hr'⟩ := GlobalTheory.VolPairExists.exists_frame h1
      have e1 : (A ρ * B.map (embOf D ρ) * N')ᴴ * Formalism.UG.Jpq P Q * A ρ =
          N'ᴴ * ((B.map (embOf D ρ))ᴴ * W.gram.map (embOf D ρ)) := by
        rw [← hA ρ]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      have e2 : (A ρ * B.map (embOf D ρ) * N')ᴴ * Formalism.UG.Jpq P Q * (A ρ * B.map (embOf D ρ) * N') =
          Formalism.UG.Jpq P' Q' := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.mul_assoc N'ᴴ, (hBτ ρ).1,
          GlobalTheory.VolPairExists.conj_frame hA' hr']
      have e3 : ((A ρ * B.map (embOf D ρ) * N')ᴴ * Formalism.UG.Jpq P Q) *ᵥ
          (A ρ *ᵥ fun i => embOf D ρ (coordTup W x 0 i)) = 0 := by
        rw [Matrix.mulVec_mulVec, e1, ← Matrix.mulVec_mulVec, (hBτ ρ).2, Matrix.mulVec_zero]
      obtain ⟨j, hj⟩ := GlobalTheory.UnfoldingCompare.exists_stab_hom hc (hAx ρ) e2 e3
      exact ⟨j, _, e2, e3, hj⟩
    choose j hj using key
    exact ⟨j, hj⟩
  have : ∀ P Q, IsTopologicalGroup (UpqT P Q) := fun P Q => inferInstanceAs (IsTopologicalGroup (Formalism.UG.Upq P Q))
  have : ∀ P Q, T2Space (UpqT P Q) := fun P Q => inferInstanceAs (T2Space (Formalism.UG.Upq P Q))
  have : ∀ P Q, BorelSpace (UpqT P Q) := fun P Q => ⟨rfl⟩
  have : ∀ P Q, LocallyCompactSpace (UpqT P Q) := fun P Q =>
    (GlobalTheory.UpqUnimodular.modelEquiv P Q).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : ∀ P Q, SecondCountableTopology (UpqT P Q) := fun P Q =>
    (GlobalTheory.UpqUnimodular.modelEquiv P Q).toHomeomorph.secondCountableTopology
  have := D.cd.haar
  have := fun P Q => GlobalTheory.UpqUnimodular.isMulRightInvariant_of_isHaarMeasure P Q (D.cd.cd P Q) (D.cd.haar P Q)
  have := fun P Q => GlobalTheory.QuotDiscrete.isInvInvariant_of_isMulRightInvariant (D.cd.cd P Q)
  have hjc : IsClosedEmbedding (piEmb j) :=
    IsClosedEmbedding.piMap fun ρ => GlobalTheory.T.isClosedEmbedding_of_isStabilizerEmbeddingUpq P Q P' Q' hc _ (hAx ρ) (j ρ) (hj ρ)
  have hjm := hjc.continuous.measurable
  obtain ⟨b, hb, hb1⟩ := GlobalTheory.T.exists_bruhatFunction_of_closedEmbedding _ _ (piEmb j) hjc (Measure.pi fun _ => D.cd.cd P' Q')
  refine ⟨GlobalTheory.T.exists_isQuotientMeasure_of_bruhat _ _ (piEmb j) hjm _ _ b hb hb1, fun ν hν => ?_⟩
  obtain ⟨i1, i2, i3⟩ := GlobalTheory.AdelicUnitaryTop.lcsc_adelicUnitary _ _ D.sp.cm.sig W.rank W.gram
  obtain ⟨i1', i2', i3'⟩ := GlobalTheory.AdelicUnitaryTop.lcsc_adelicUnitary _ _ D.sp.cm.sig W'.rank W'.gram
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig W.gram
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.borelHA D.sp.cm.sig W.gram
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig W'.gram
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.borelHA D.sp.cm.sig W'.gram
  have := hμ.1
  have := hμ'.1
  have hK := (isOpen_stab (σ := D.sp.cm.sig) W.gram L hLs.1 hLs.2.1).measurableSet
  have hK' := (isOpen_stab (σ := D.sp.cm.sig) W'.gram L' hLs'.1 hLs'.2.1).measurableSet
  have hdet' : ∀ ρ, (W'.gram.map (embOf D ρ)).det ≠ 0 := fun ρ => by
    have : (W'.gram.map (embOf D ρ)).det = embOf D ρ W'.gram.det := ((embOf D ρ).map_det W'.gram).symm
    rw [this]
    exact (map_ne_zero _).2 hJ'.2
  choose A' hA' hAj using fun ρ => GlobalTheory.T.exists_complement_frame_compatible_stabilizerEmbedding P Q P' Q' _ _ hc hM' _ _ _ _ (A ρ) (hA ρ) (hBτ ρ).1 (hdet' ρ)
    (hBτ ρ).2 (hAx ρ) (j ρ) (hj ρ)
  obtain ⟨⟨N, hN, hN'⟩, ψ, hψ, hψA, hψm⟩ := GlobalTheory.T.map_restrict_latticeStabiliser_measure_eq_compactDual _ _ _ hcm _ (embOf D) θ hθ _ P Q hM W.gram hJ.2 A hA L hK D.cd μ
    (by rw [hLc]; exact (hμ.2.2 θ hθ).2 A hA)
  obtain ⟨-, ψ', hψ', hψA', hψm'⟩ := GlobalTheory.T.map_restrict_latticeStabiliser_measure_eq_compactDual _ _ _ hcm _ (embOf D) θ hθ _ P' Q' hM' W'.gram hJ'.2 A' hA' L' hK' D.cd μ'
    (by rw [hLc']; exact (hμ'.2.2 θ hθ).2 A' hA')
  obtain ⟨hpt, hpt'⟩ := GlobalTheory.T.exists_measurable_realOrbitMap_of_adelicOrbit _ _ _ hcm _ (embOf D) hτ θ hθ _ P Q W.gram A N hN hN' (coordTup W x)
  refine ⟨hpt, fun pt hp Φi hΦ => ?_⟩
  obtain ⟨hpm, hpi, hph⟩ := hpt' pt hp
  obtain ⟨φ, hφc, hφi, hφr, hφB, hφΓ⟩ := GlobalTheory.T.exists_adelic_unitary_complement_range_stabiliser _ _ _ hcm _ _ W.gram W'.gram B (coordTup W x) hMM hJ hJ' hB hBx hx0
  have hφx : ∀ g, φ g ∈ Hstab (AF D.host.F) D.sp.cm.sig W.gram (coordTup W x) := fun g => hφr ▸ ⟨g, rfl⟩
  have hφψ : ∀ g, ψ (φ g) = piEmb j (ψ' g) := fun g => funext fun ρ =>
    hAj ρ _ _ _ _ (infMat_fix (hθ ρ) (hφx g)) (infMat_frame (hθ ρ) (hφB g)) (hψA (φ g) ρ) (hψA' g ρ)
  obtain ⟨u, hu, hu1, hu2⟩ := GlobalTheory.T.exists_unfoldingKernel_levelSubgroup_bruhat_alt _ _ _ _ μ μ' _ _ _ _ hK hK' φ ψ ψ' (piEmb j) hψ.measurable hψ'.measurable hjm
    (fun g => GlobalTheory.T.latHat_stabiliser_iff_complement_frameRel hT _ _ _ hcm (unramified_host D) _ _ W.gram W'.gram B (coordTup W x) hMM hJ hJ' hB hBx hx0 L L'
      hLs β hβ hxL' hxx (fun y => by rw [hLc', ← SetLike.mem_coe, hLc]; exact hBL y) _ g (hφx g) (hφB g))
    hφψ hψm hψm' b hb hb1 (fun t => Φi (pt t)) (hΦ.comp hpm)
    (fun s t => congrArg Φi (hpi _ _ fun ρ => (hj ρ).inv_mul_fix (s ρ) (t ρ))) ν hν
  obtain ⟨hw1, hw2⟩ := rational_orbit D.sp.cm W x hx hβ0
  have : Countable (ratPts (AF D.host.F) D.sp.cm.sig W.gram) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma _ _
  have : Countable (ratPts (AF D.host.F) D.sp.cm.sig W'.gram) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.countableGamma _ _
  rw [← hu1]
  refine GlobalTheory.T.lintegral_tsum_orbit_unfold_alt _ _ _ {x' : W.V // W.hT x' x' = algebraMap _ _ β} μ μ' (ratPts _ _ _) (ratPts _ _ _) 𝓕 𝓕' h𝓕 h𝓕' φ
    hφc.measurable hφi hφΓ _ hφr
    (fun x' => ratTup (F := D.host.F) (AF D.host.F) (coordTup W x'.1)) hw1 hw2 u hu
    (phiLat (L0c D W) Φi) fun h => ?_
  · rw [hu2, hph h (ψ h) (hψA h)]
    refine congrArg (· * _) ?_
    have h1 := GlobalTheory.T.finPart_inv_smul_mem_latHat_iff_stab_mul_level hT _ _ _ hcm (unramified_host D) _ W.gram hJ L hLs β hβ (coordTup W x) hxL' hxx h
    have h2 : (L : Set _) = L0c D W := hLc
    rw [← h2]
    refine Set.indicator_eq_indicator (h1.trans ⟨?_, ?_⟩) rfl
    · rintro ⟨a, ha, h3⟩
      obtain ⟨g, rfl⟩ : a ∈ φ.range := hφr ▸ ha
      exact ⟨g, h3⟩
    · rintro ⟨g, h3⟩
      exact ⟨_, hφx g, h3⟩
end GlobalTheory.VolumeUnfolding
