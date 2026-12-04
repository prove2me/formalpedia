-- Prove2me | solution 1 for Formalism.L2.SG.TermOp.IdBlocks.schur_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:18:08.625018+00:00
-- url     : https://prove2.me/submissions/493e1c79-10a1-4af7-8826-5fa7692dc8ca

import Definitions.hex_6e.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_KExpCut
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_f4.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHNeat
import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Theorems.hex_d5.hex_06.Thm_Formalism_L2_SG_TermOp_IdBlocks_schur_scalar
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d7.hex_82.Thm_Formalism_MainNotions_BridgeLemma_LocGen_pow
import Theorems.hex_10.hex_b6.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_pow
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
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



set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks
variable {G V : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]
namespace Formalism.L2.SG.TermOp.IdBlocks
theorem _root_.solution (H : Set G) (π : G → (V →L[ℂ] V)) (μ : Measure G) [IsFiniteMeasure μ]
    (hc : μ Hᶜ = 0) (hm : ∀ g ∈ H, ∀ h ∈ H, π (g * h) = π g * π h)
    (hu : ∀ g ∈ H, ∀ x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (hi : ∀ g ∈ H, μ.map (fun x => g * x) = μ)
    (hmeas : ∀ g : G, Measurable (fun x : G => g * x)) (hs : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)
    (hirr : IrrOn H π) (w ξ : V) :
    ∫ g, ‖⟪π g w, ξ⟫_ℂ‖ ^ 2 ∂μ = μ.real Set.univ * ‖w‖ ^ 2 * ‖ξ‖ ^ 2 / Module.finrank ℂ V := by
  have hae : ∀ᵐ g ∂μ, g ∈ H := by
    rw [ae_iff]; exact hc
  have hnorm : ∀ g ∈ H, ‖π g w‖ = ‖w‖ := fun g hg => by
    rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, hu g hg]
  let F : V → G → V := fun x g => ⟪π g w, x⟫_ℂ • π g w
  have hFm : ∀ x, AEStronglyMeasurable (F x) μ := fun x =>
    ((hs w).inner aestronglyMeasurable_const).smul (hs w)
  have hFi : ∀ x, Integrable (F x) μ := by
    intro x
    refine Integrable.of_bound (hFm x) (‖w‖ * ‖x‖ * ‖w‖) ?_
    filter_upwards [hae] with g hg
    calc ‖F x g‖ = ‖⟪π g w, x⟫_ℂ‖ * ‖π g w‖ := norm_smul _ _
      _ ≤ ‖π g w‖ * ‖x‖ * ‖π g w‖ := by gcongr; exact norm_inner_le_norm _ _
      _ = _ := by rw [hnorm g hg]
  let T : V →ₗ[ℂ] V :=
    { toFun := fun x => ∫ g, F x g ∂μ
      map_add' := by
        intro x y
        rw [← integral_add (hFi x) (hFi y)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        simp only [F, inner_add_right, add_smul]
      map_smul' := by
        intro c x
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        simp only [F, inner_smul_right, mul_smul] }
  have hT : ∀ x, T x = ∫ g, F x g ∂μ := fun x => rfl
  have hcomm : ∀ k ∈ H, ∀ x, T (π k x) = π k (T x) := by
    intro k hk x
    rw [hT, hT, ← (π k).integral_comp_comm (hFi x)]
    have h1 : ∫ g, π k (F x g) ∂μ = ∫ g, F (π k x) (k * g) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with g hg
      simp only [F, map_smul]
      rw [hm k hk g hg]
      show _ = ⟪π k (π g w), π k x⟫_ℂ • π k (π g w)
      rw [hu k hk]
    rw [h1, ← integral_map (hmeas k).aemeasurable (by rw [hi k hk]; exact hFm (π k x)), hi k hk]
  obtain ⟨c, hcT⟩ := schur_scalar H π hirr T hcomm
  have hq : ∀ x, ⟪x, T x⟫_ℂ = ((∫ g, ‖⟪π g w, x⟫_ℂ‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro x
    rw [hT, ← integral_inner (hFi x), ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [F, inner_smul_right]
    rw [← inner_conj_symm x (π g w), Complex.mul_conj']
    push_cast; ring
  have hbd : ∀ x, Integrable (fun g => ‖⟪π g w, x⟫_ℂ‖ ^ 2) μ := by
    intro x
    refine Integrable.of_bound (((hs w).inner aestronglyMeasurable_const).norm.pow 2) ((‖w‖ * ‖x‖) ^ 2) ?_
    filter_upwards [hae] with g hg
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := norm_inner_le_norm (𝕜 := ℂ) (π g w) x
    rw [hnorm g hg] at this
    gcongr

  set b := stdOrthonormalBasis ℂ V
  have htr : (c * Module.finrank ℂ V : ℂ) = ((μ.real Set.univ * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : ∀ i, ⟪b i, T (b i)⟫_ℂ = c := by
      intro i; rw [hcT, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
    have e2 : ∑ i, ⟪b i, T (b i)⟫_ℂ = c * Module.finrank ℂ V := by
      simp only [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [← e2]
    simp only [hq]
    rw [← Complex.ofReal_sum, ← integral_finsetSum _ (fun i _ => hbd (b i))]
    congr 1
    have : ∀ g, ∑ i, ‖⟪π g w, b i⟫_ℂ‖ ^ 2 = ‖π g w‖ ^ 2 := by
      intro g
      simp_rw [norm_inner_symm (π g w)]
      exact b.sum_sq_norm_inner_right (π g w)
    simp_rw [this]
    rw [integral_congr_ae (g := fun _ => ‖w‖ ^ 2) (by filter_upwards [hae] with g hg; rw [hnorm g hg])]
    simp [Measure.real]
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ V) with hd | hd
  · have : Subsingleton V := Module.finrank_zero_iff.1 hd
    rw [Subsingleton.elim ξ 0]; simp [hd]
  · have hq2 := hq ξ
    rw [hcT, inner_smul_right, inner_self_eq_norm_sq_to_K] at hq2
    have hdn : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hc' : c = ((μ.real Set.univ * ‖w‖ ^ 2 : ℝ) : ℂ) / Module.finrank ℂ V := by
      rw [← htr]; field_simp
    rw [hc'] at hq2
    have e : ((μ.real Set.univ * ‖w‖ ^ 2 * ‖ξ‖ ^ 2 / Module.finrank ℂ V : ℝ) : ℂ) =
        ((μ.real Set.univ * ‖w‖ ^ 2 : ℝ) : ℂ) / (Module.finrank ℂ V : ℂ) * ((‖ξ‖ : ℂ) ^ 2) := by
      push_cast; ring
    exact_mod_cast (hq2.symm.trans e.symm)
end Formalism.L2.SG.TermOp.IdBlocks
