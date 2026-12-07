-- Prove2me | solution 1 for GlobalTheory.RealInd.Stages.exists_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:19:44.531786+00:00
-- url     : https://prove2.me/submissions/27705479-daad-4058-bcb0-78297040a381

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_d0.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrOfNotMem
import Definitions.hex_f0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsometryIntertwinesEnvelopingStatement
import Definitions.hex_ef.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RefineIsotropicFlagStatement
import Definitions.hex_f6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitTorusRefinedFlagStatement
import Definitions.hex_97.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviCommutesSplitTorusStatement
import Definitions.hex_6c.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitTorusLeviSumVanishesStatement
import Definitions.hex_81.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviConjugatesUnipotentRefinedStatement
import Definitions.hex_3f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RefinedFlagHalfSumOfRootsStatement
import Definitions.hex_b8.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionInStagesRestrictionStatement
import Definitions.hex_39.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StageFunctionContinuousStatement
import Definitions.hex_45.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionInStagesIntertwiningStatement
import Definitions.hex_ff.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StageFunctionNormIntegralStatement
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StageParameterPairingShiftStatement
import Definitions.hex_fc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PositiveInducedModuleShift
import Theorems.hex_1d.hex_36.Thm_Formalism_FrobeniusOrbits_Principal_pairing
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
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_be.hex_36.Thm_GlobalTheory_RealInd_Stages_stageFun_of_mem
import Theorems.hex_1a.hex_f3.Thm_GlobalTheory_RealInd_exists_isIndModel
import Theorems.hex_56.hex_b1.Thm_GlobalTheory_RealInd_mem_indFun_top
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_6b.hex_f9.Thm_GlobalTheory_T_induction_in_stages_intertwining
import Theorems.hex_e0.hex_72.Thm_GlobalTheory_T_induction_in_stages_restriction
import Theorems.hex_53.hex_3a.Thm_GlobalTheory_T_levi_commutes_split_torus
import Theorems.hex_9a.hex_7c.Thm_GlobalTheory_T_levi_conjugates_unipotent_refined
import Theorems.hex_9a.hex_75.Thm_GlobalTheory_T_refine_isotropic_flag
import Theorems.hex_68.hex_69.Thm_GlobalTheory_T_refined_flag_half_sum_of_roots
import Theorems.hex_8c.hex_ff.Thm_GlobalTheory_T_split_torus_levi_sum_vanishes
import Theorems.hex_39.hex_f0.Thm_GlobalTheory_T_split_torus_refined_flag
import Theorems.hex_d1.hex_40.Thm_GlobalTheory_T_stage_function_continuous
import Theorems.hex_d4.hex_ab.Thm_GlobalTheory_T_stage_function_norm_integral
import Theorems.hex_b0.hex_19.Thm_GlobalTheory_T_stage_parameter_pairing_shift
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
open GlobalTheory.RealInd.Stages Finset GlobalTheory.FlagMeas Formalism.REAL
open GlobalTheory GlobalTheory.RealInd GlobalTheory.RealInd.Stages
namespace GlobalTheory.RealInd.Stages
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} (I : IndModule ε) (h : 0 < I.a)
    (hTL : GlobalTheory.Published.Langlands.TemperedLevi) :
    ∃ (I' : IndModule ε) (h' : 0 < I'.a), I'.j ⟨0, h'⟩ = 1 ∧ (I'.s ⟨0, h'⟩).re = (I.s ⟨0, h⟩).re ∧
      ∃ T : I'.H →ₗᵢ[ℂ] I.H, ∀ (g : UJ ε) (w : I'.H), T (I'.ρ (uMat g) w) = I.ρ (uMat g) (T w) := by
  obtain ⟨b, W', β, p, hW', hp, hl, hβ, hpos⟩ := GlobalTheory.T.refine_isotropic_flag I.flag
  have h6 := GlobalTheory.T.refined_flag_half_sum_of_roots n I.j hβ hpos
  have hp0 : p 0 = 0 := Fin.ext (by rw [hpos]; simp)
  have hb : 0 < b := by
    have := (h6 ⟨0, h⟩).1
    have h1 := I.pos ⟨0, h⟩
    have h2 : #{l | β l = ⟨0, h⟩} ≤ b := (card_filter_le _ _).trans (by simp)
    omega
  have hβ0 : β ⟨0, hb⟩ = ⟨0, h⟩ := by
    refine (hβ _ _).2 ⟨?_, ?_⟩
    · rw [show (⟨0, h⟩ : Fin I.a).castSucc = 0 from rfl, hp0]; exact Fin.zero_le _
    · obtain ⟨l, hl0⟩ : (univ.filter (fun l => β l = ⟨0, h⟩)).Nonempty := by
        rw [← card_pos, (h6 ⟨0, h⟩).1]; exact I.pos _
      have := ((hβ l ⟨0, h⟩).1 (mem_filter.1 hl0).2).2
      rw [Fin.lt_iff_val_lt_val] at this ⊢
      simp only [Fin.coe_castSucc] at this ⊢
      omega
  obtain ⟨U, _, _, _, τ, y, hτ, hμ⟩ := hTL n ε I.toDatum b W' hW' (fun i => ⟨p i, hp i⟩) hl
  have hKM : IsCompact ((KG ε : Set (UJ ε)) ∩ (I.M : Set (UJ ε))) :=
    (isCompact_iff_compactSpace.2 (instCompactKG n ε)).inter_right (isClosed_leviOne I.flag I.pos)
  haveI : CompactSpace ↥(KG ε ⊓ I.M) := isCompact_iff_compactSpace.1 hKM
  let μ : Measure ↥(KG ε ⊓ I.M) := Measure.haarMeasure ⊤
  haveI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨ι, hι⟩ := hμ μ inferInstance inferInstance
  set s' := stageS I.j β I.s y with hs'def
  obtain ⟨H', _, _, _, ρ', ι', hm'⟩ := exists_isIndModel (σ := τ) hW' (fun _ => le_rfl)
    (fun m hm => hτ.2.2.1.2.1 _ ⟨m, hm, rfl⟩) s'
  let D' : Datum ε :=
    { a := b
      j := fun _ => 1
      W := W'
      flag := hW'
      pos := fun _ => le_rfl
      V := U
      σ := τ
      temp := hτ
      s := s' }
  let I' : IndModule ε := { D' with H := H', ρ := ρ', ι := ι', model := hm' }
  have h9 := GlobalTheory.T.stage_parameter_pairing_shift n I.j β I.s y I.pos (fun i => (h6 i).1) (fun i => (h6 i).2)
  have hs : ∀ x t, IsSplit ε W' x t → t ∈ leviOne ε I.W →
      pairing (fun _ => 1) s' x = pairing (fun _ => 1) (fun l => Complex.I * y l) x :=
    fun x t ht hm => h9.2 x (GlobalTheory.T.split_torus_levi_sum_vanishes hW' hp hβ ht hm)
  have h1 : ∀ v, τ 1 v = v := fun v => by
    rw [hτ.2.2.1.1.1]; rfl
  have hmem : ∀ F ∈ I'.fns, ∀ g, restr I.M F g ∈ indFun I.M (fun _ => 1) W' τ (fun l => Complex.I * y l) := fun F hF g => GlobalTheory.T.induction_in_stages_restriction τ s' y hs hF g
  have hcont : ∀ F ∈ I'.fns, Continuous F := fun F hF => (mem_indFun_top.1 hF).1
  have hΦ : ∀ F ∈ I'.fns, stageFun I.M _ ι F ∈ I.fns := fun F hF => mem_indFun_top.2
    ⟨GlobalTheory.T.stage_function_continuous I.M _ ι μ hι.norm_sq (hcont F hF) (hmem F hF),
     GlobalTheory.T.induction_in_stages_intertwining τ I.σ I.s s' _ ι (fun m hm u hu => GlobalTheory.T.levi_conjugates_unipotent_refined I.flag hW' hp hl hβ m hm.1 u hu)
      (fun x t ht => ⟨GlobalTheory.T.split_torus_refined_flag I.flag hW' hp hl hβ ht, fun m hm => GlobalTheory.T.levi_commutes_split_torus I.flag ht m hm.1⟩) h1 h9.1 hι.transl hF
      (hmem F hF)⟩
  let Φ : I'.fns →ₗ[ℂ] I.fns :=
    { toFun := fun F => ⟨stageFun I.M _ ι F.1, hΦ F.1 F.2⟩
      map_add' := fun F G => Subtype.ext (funext fun g => by
        change stageFun I.M _ ι (F.1 + G.1) g = stageFun I.M _ ι F.1 g + stageFun I.M _ ι G.1 g
        rw [stageFun_of_mem ι (hmem _ (I'.fns.add_mem F.2 G.2) g), stageFun_of_mem ι (hmem _ F.2 g),
          stageFun_of_mem ι (hmem _ G.2 g), ← map_add]
        exact congrArg ι (Subtype.ext (funext fun m => by
          by_cases hm : m ∈ I.M <;> simp [restr, hm])))
      map_smul' := fun c F => Subtype.ext (funext fun g => by
        change stageFun I.M _ ι (c • F.1) g = c • stageFun I.M _ ι F.1 g
        rw [stageFun_of_mem ι (hmem _ (I'.fns.smul_mem c F.2) g), stageFun_of_mem ι (hmem _ F.2 g), ← map_smul]
        exact congrArg ι (Subtype.ext (funext fun m => by
          by_cases hm : m ∈ I.M <;> simp [restr, hm]))) }
  have hnorm : ∀ F : I'.fns, ‖I.ι (Φ F)‖ = ‖ι' F‖ := fun F =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      rw [I.model.norm_sq, hm'.norm_sq]
      exact GlobalTheory.T.stage_function_norm_integral I.M _ ι μ hι.norm_sq (hcont _ F.2) (hmem _ F.2))
  have hΦtr : ∀ (F : I'.fns) (g : UJ ε),
      (Φ ⟨fun g' => F.1 (g' * g), indFun_mul_right F.2 trivial⟩).1 = fun g' => (Φ F).1 (g' * g) := fun F g =>
    funext fun g' => by
      change stageFun I.M _ ι (fun g' => F.1 (g' * g)) g' = stageFun I.M _ ι F.1 (g' * g)
      have : restr I.M (fun g' => F.1 (g' * g)) g' = restr I.M F.1 (g' * g) := funext fun m => by
        simp only [restr, mul_assoc]
      unfold stageFun
      rw [this]
  have hbd : ∃ C, ∀ F, ‖(I.ι ∘ₗ Φ) F‖ ≤ C * ‖ι' F‖ := ⟨1, fun F => by rw [one_mul]; exact (hnorm F).le⟩
  let T₀ := (I.ι ∘ₗ Φ).extendOfNorm ι'
  have hT₀ : ∀ F, T₀ (ι' F) = I.ι (Φ F) := LinearMap.extendOfNorm_eq hm'.dense hbd
  have hiso : ∀ v, ‖T₀ v‖ = ‖v‖ := fun v =>
    hm'.dense.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun F => by rw [hT₀]; exact hnorm F
  refine ⟨I', hb, rfl, ?_, ⟨T₀.toLinearMap, hiso⟩, fun g w => ?_⟩
  · change (s' ⟨0, hb⟩).re = _
    simp [hs'def, stageS, hβ0]
  · change T₀ (ρ' (uMat g) w) = I.ρ (uMat g) (T₀ w)
    refine hm'.dense.induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun F => ?_
    rw [hm'.transl g trivial F ⟨_, indFun_mul_right F.2 trivial⟩ (fun _ => rfl), hT₀, hT₀]
    exact (I.model.transl g trivial (Φ F) _ (fun g' => congrFun (hΦtr F g) g')).symm
end GlobalTheory.RealInd.Stages
