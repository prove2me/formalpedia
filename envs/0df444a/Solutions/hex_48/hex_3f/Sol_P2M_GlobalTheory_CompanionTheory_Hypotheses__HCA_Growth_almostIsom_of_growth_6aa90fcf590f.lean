-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_almostIsom_of_growth_6aa90fcf590f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:58.295873+00:00
-- url     : https://prove2.me/submissions/fb9ed6a8-0ecb-4564-a166-b27879b8dbe1

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
import Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
import Theorems.hex_7e.hex_4e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_smul_a8bd35d3a115
import Theorems.hex_f9.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_conj_332e026906af
import Theorems.hex_c6.hex_10.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_add_8040e46101e2
import Theorems.hex_70.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_norm_le_f6d74d730305
import Theorems.hex_7a.hex_6c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_lower_19c5a8dc4840
import Theorems.hex_c8.hex_ab.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_avg_growth_5361304d5dd7
import Theorems.hex_65.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_continuous_wt_b3160d6fd68c
import Theorems.hex_3f.hex_02.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_one_75739b100899
import Theorems.hex_8b.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_mul_exp_le_7a6d4a91811a
import Theorems.hex_de.hex_e5.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_wt_pos_6f198aab2757
import Theorems.hex_c1.hex_be.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_exists_uMat_eq_7a013666fe67
import Theorems.hex_bc.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_Growth_continuous_uMat_6e5c10b90e01
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_0f.hex_c3.Thm_Formalism_L2_DIV_CSD_wt_pos
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_11.hex_f4.Thm_GlobalTheory_FlagLeviGroup_continuous_uMat
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
open MeasureTheory GroundTheory.Heights₂.Theta.SecondKind
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hrep : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) π) (hc : ∀ v, ContinuousOn (fun g => π g v) (UJset ε))
    (hg : ∃ C b : ℝ, 0 < C ∧ 0 ≤ b ∧ ∀ g ∈ UJset ε, ∀ x, ‖π g x‖ ≤ C * wt g ^ b * ‖x‖)
    (hv : ∃ b : ℝ, 0 ≤ b ∧ ∀ b' : ℝ, b ≤ b' →
      MeasureTheory.Integrable (fun g : UJ ε => wt (uMat g) ^ (-b')) (Formalism.REAL.muG ε).inv) :
    AlmostIsom (UJset ε) π := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun x y => ⟪x, y⟫_ℂ, 1, 1, 0, one_pos, zero_le_one, le_rfl,
      fun x y z => inner_add_right _ _ _, fun c x y => inner_smul_right _ _ _,
      fun x y => (inner_conj_symm y x).symm, fun x => ?_, fun x y => ?_, fun X _ t x => ?_⟩
    · rw [one_mul]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) x).ge
    · rw [one_mul]
      exact norm_inner_le_norm _ _
    · have h1 : NormedSpace.exp (t • X) = 1 := Subsingleton.elim _ _
      rw [h1, hrep.1]
      simp
  obtain ⟨C, b, hC, hb, hgr⟩ := hg
  obtain ⟨b0, hb0, hint⟩ := hv
  have hw : Continuous fun g : UJ ε => wt (uMat g) := continuous_wt.comp continuous_uMat
  have hwp : ∀ g : UJ ε, 0 < wt (uMat g) := wt_pos hn
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = b0 + 2 * b := ⟨_, rfl⟩
  have hb'0 : 0 ≤ b' := by rw [hb']; positivity
  have hb0' : b0 ≤ b' := by rw [hb']; linarith
  let φ : UJ ε → ℝ := fun g => wt (uMat g) ^ (-b')
  let Bf : UJ ε → ℝ := fun g => C ^ 2 * wt (uMat g) ^ (-b0)
  let ρ : UJ ε → (H →L[ℂ] H) := fun g => π (uMat g)
  have hφ : Continuous φ := hw.rpow_const fun g => Or.inl (hwp g).ne'
  have hφ0 : ∀ g, 0 < φ g := fun g => Real.rpow_pos_of_pos (hwp g) _
  have hρ : ∀ v, Continuous fun g => ρ g v := fun v =>
    (hc v).comp_continuous continuous_uMat fun g => g.2
  have hB : MeasureTheory.Integrable Bf (Formalism.REAL.muG ε).inv := (hint b0 le_rfl).const_mul _
  have hφI : MeasureTheory.Integrable φ (Formalism.REAL.muG ε).inv := hint b' hb0'
  have hbd : ∀ g x y, φ g * (‖ρ g x‖ * ‖ρ g y‖) ≤ Bf g * (‖x‖ * ‖y‖) := by
    intro g x y
    have hwb : 0 ≤ wt (uMat g) ^ b := (Real.rpow_pos_of_pos (hwp g) _).le
    have h1 := hgr _ g.2 x
    have h2 := hgr _ g.2 y
    have e : φ g * (wt (uMat g) ^ b * wt (uMat g) ^ b) = wt (uMat g) ^ (-b0) := by
      simp only [φ]
      rw [← Real.rpow_add (hwp g), ← Real.rpow_add (hwp g), hb']
      congr 1
      ring
    calc φ g * (‖ρ g x‖ * ‖ρ g y‖)
        ≤ φ g * ((C * wt (uMat g) ^ b * ‖x‖) * (C * wt (uMat g) ^ b * ‖y‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (hφ0 g).le
      _ = C ^ 2 * (φ g * (wt (uMat g) ^ b * wt (uMat g) ^ b)) * (‖x‖ * ‖y‖) := by ring
      _ = Bf g * (‖x‖ * ‖y‖) := by rw [e]

  let S : Set (UJ ε) := {g | wt (uMat g) < n + 1} ∩ {g | wt (uMat g⁻¹) < n + 1}
  have hSo : IsOpen S := (isOpen_lt hw continuous_const).inter
    (isOpen_lt (hw.comp continuous_inv) continuous_const)
  have hS1 : (1 : UJ ε) ∈ S := by
    have h1 : wt (uMat (1 : UJ ε)) = n := wt_one
    refine ⟨?_, ?_⟩
    · show wt (uMat (1 : UJ ε)) < n + 1
      linarith
    · show wt (uMat (1 : UJ ε)⁻¹) < n + 1
      rw [inv_one]
      linarith
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = C * ((n : ℝ) + 1) ^ b := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDdef]; positivity
  have hDS : ∀ g ∈ S, ∀ x, ‖x‖ ≤ D * ‖ρ g x‖ := by
    intro g hgS x
    have e : π (uMat g⁻¹) (π (uMat g) x) = x := by
      have h1 : π (uMat g⁻¹ * uMat g) = (π (uMat g⁻¹)).comp (π (uMat g)) :=
        hrep.2 _ (g⁻¹).2 _ g.2
      have h2 : uMat g⁻¹ * uMat g = 1 := by
        show uMat (g⁻¹ * g) = 1
        rw [inv_mul_cancel]
        rfl
      rw [h2, hrep.1] at h1
      exact (DFunLike.congr_fun h1 x).symm
    have h3 := hgr _ (g⁻¹).2 (π (uMat g) x)
    rw [e] at h3
    refine h3.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [hDdef]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hwp _).le (le_of_lt hgS.2) hb) hC.le
  have hmS : 0 < ∫ g in S, φ g ∂(Formalism.REAL.muG ε).inv := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (.of_forall fun g => (hφ0 g).le) hφI.integrableOn]
    have hsupp : Function.support φ = Set.univ :=
      Set.eq_univ_of_forall fun g => (hφ0 g).ne'
    rw [hsupp, Set.univ_inter]
    exact hSo.measure_pos _ ⟨1, hS1⟩
  refine ⟨avgForm (Formalism.REAL.muG ε).inv φ ρ, (∫ g in S, φ g ∂(Formalism.REAL.muG ε).inv) / D ^ 2,
    ∫ g, Bf g ∂(Formalism.REAL.muG ε).inv, 2 * b', by positivity,
    MeasureTheory.integral_nonneg fun g => mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos (hwp g) _).le,
    by positivity, avg_add hφ hφ0 hρ hB hbd, avg_smul, avg_conj,
    avg_lower hφ hφ0 hρ hB hbd hφI hSo.measurableSet hD hDS, avg_norm_le hφ hφ0 hρ hB hbd, ?_⟩
  intro X hX t x
  obtain ⟨h, hh⟩ := exists_uMat_eq (hX t)
  have hmul : ∀ g g', ρ (g * g') = (ρ g).comp (ρ g') := fun g g' => hrep.2 _ g.2 _ g'.2
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = 2 * (|t| * mnorm X) := ⟨_, rfl⟩
  have hφc : ∀ g, φ (g * h⁻¹) ≤ Real.exp (b' * l) * φ g := by
    intro g
    have h1 : wt (uMat g) ≤ wt (uMat (g * h⁻¹)) * Real.exp l := by
      have h2 := wt_mul_exp_le hn (uMat (g * h⁻¹)) X t
      rw [← hh, ← hl] at h2
      have h3 : uMat (g * h⁻¹) * uMat h = uMat g := by
        show uMat (g * h⁻¹ * h) = uMat g
        rw [inv_mul_cancel_right]
      rwa [h3] at h2
    have h4 : wt (uMat g) * Real.exp (-l) ≤ wt (uMat (g * h⁻¹)) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact h1
    have h5 : 0 < wt (uMat g) * Real.exp (-l) := mul_pos (hwp g) (Real.exp_pos _)
    calc φ (g * h⁻¹) ≤ (wt (uMat g) * Real.exp (-l)) ^ (-b') :=
          Real.rpow_le_rpow_of_nonpos h5 h4 (by linarith)
      _ = Real.exp (b' * l) * φ g := by
          rw [Real.mul_rpow (hwp g).le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm]
          congr 2
          ring
  have key := avg_growth (μ := (Formalism.REAL.muG ε).inv) hφ hφ0 hρ hB hbd hmul h hφc x
  have e : ρ h = π (NormedSpace.exp (t • X)) := by
    simp only [ρ]
    rw [hh]
  rw [e] at key
  refine key.trans (le_of_eq ?_)
  congr 2
  rw [hl]
  ring
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
