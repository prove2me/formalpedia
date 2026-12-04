-- Prove2me | solution 1 for Formalism.L2.KerInert.Dict.biadd_of_ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:28:00.503964+00:00
-- url     : https://prove2.me/submissions/eaf2823a-314e-4c6d-be48-d8271ad2d55a

import Definitions.hex_7c.hex_08.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementBeW
import Definitions.hex_dc.hex_d0.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeW
import Definitions.hex_f0.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstGeometricConditionOfProperties
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_cd.hex_6c.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ConstantCoeffSubstOfZero
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_90.hex_3f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_BeWInertOfSigma
import Theorems.hex_0e.hex_60.Thm_Formalism_L2_KerInert_Dict_be_eq
import Theorems.hex_6f.hex_3c.Thm_Formalism_L2_KerInert_Dict_simeq_of_sub
import Theorems.hex_c2.hex_7c.Thm_Formalism_L2_KerInert_Dict_integral_X
import Theorems.hex_26.hex_99.Thm_Formalism_ELL_FormalGroupPointsHom_integral_X
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ab.hex_f8.Thm_Formalism_FG_FormalGroupCoefficients_integral_X
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_76.hex_13.Thm_Formalism_G_LogP_hs3
import Theorems.hex_07.hex_6a.Thm_Formalism_G_LogP_subst2_subst
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_87.hex_49.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLawNegation_integral_X
import Theorems.hex_43.hex_1f.Thm_Formalism_InvariantFactorPaths_G7_FrobeniusSubstitution_integral_X
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_5b.hex_4c.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs3
import Theorems.hex_67.hex_93.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_integral_X
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
import Theorems.hex_4f.hex_f6.Thm_Formalism_InvariantFactorPaths_G7_TwoS_integral_X
import Theorems.hex_f1.hex_da.Thm_Formalism_L2_KerInert_Dict_formal_addition_agree
import Theorems.hex_4d.hex_04.Thm_Formalism_L2_KerInert_Dict_intModel_of_ok
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_f7.hex_51.Thm_Formalism_L2_Th1_A_bridgeLaw
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_e5.hex_0d.Thm_Formalism_L2_Th1_B_Jets_integral_X
import Theorems.hex_c1.hex_a9.Thm_Formalism_L2_Th1_B_law_constantCoeff_subst2
import Theorems.hex_38.hex_20.Thm_Formalism_L2_Th1_B_weierstrass_biadditive_mod_equiv
import Theorems.hex_25.hex_f8.Thm_Formalism_L2_Th1_D_FormalExponential_integral_X
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_b6.hex_bb.Thm_Formalism_L2_Th1_D_Pair_hs3
import Theorems.hex_6b.hex_0a.Thm_Formalism_L2_Th1_D_Pair_simeq_of_sub
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_f8.hex_13.Thm_Formalism_MainNotions_Ext_CutA_norm_two_cp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_e8.hex_c0.Thm_PI_ExpIntWProof_Key_Fx_add
import Theorems.hex_98.hex_6d.Thm_PI_SZGW_be_eq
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Dict
open Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Dict
theorem _root_.solution (g : G1 p) (hOk : g.Ok) (hp : p ≠ 2) (s2 : ℂ_[p])
    (hph : g.ph = Formalism.L2.Th1.B.phW g.W s2) :
    Formalism.MainNotions.GL3Theta.Simeq (g.be (g.add (Xv 0) (Xv 1)) (Xv 2) : MvPowerSeries (Fin 3) ℂ_[p])
      (g.be (Xv 0) (Xv 2) + g.be (Xv 1) (Xv 2)) ∧
    Formalism.MainNotions.GL3Theta.Simeq (g.be (Xv 0) (g.add (Xv 1) (Xv 2)) : MvPowerSeries (Fin 3) ℂ_[p])
      (g.be (Xv 0) (Xv 1) + g.be (Xv 0) (Xv 2)) := by
  have hL := (Formalism.L2.Th1.A.bridgeLaw ℂ_[p] g.W (intModel_of_ok hOk)).1
  have hF : MvPowerSeries.constantCoeff (Formalism.L2.Th1.A.fgl g.W) = 0 := hL.1
  obtain ⟨-, hsym, hd1, -⟩ := Formalism.L2.Th1.B.weierstrass_biadditive_mod_equiv ℂ_[p] g.W s2 (intModel_of_ok hOk)
    (Formalism.MainNotions.Ext.CutA.norm_two_cp hp)
  have cX : ∀ i : Fin 3, MvPowerSeries.constantCoeff (MvPowerSeries.X i : MvPowerSeries (Fin 3) ℂ_[p]) = 0 :=
    fun i => by simp
  have hadd : ∀ i j : Fin 3, g.add (Xv i) (Xv j) =
      MvPowerSeries.subst ![(MvPowerSeries.X i : MvPowerSeries (Fin 3) ℂ_[p]), MvPowerSeries.X j]
        (Formalism.L2.Th1.A.fgl g.W) :=
    fun i j => formal_addition_agree p g hOk _ _ _ (cX i) (cX j)
  have cA : ∀ i j : Fin 3, MvPowerSeries.constantCoeff (MvPowerSeries.subst
      ![(MvPowerSeries.X i : MvPowerSeries (Fin 3) ℂ_[p]), MvPowerSeries.X j] (Formalism.L2.Th1.A.fgl g.W)) = 0 :=
    fun i j => Formalism.L2.Th1.B.law_constantCoeff_subst2 _ hF _ _ (cX i) (cX j)
  have hbe := fun (a b : MvPowerSeries (Fin 3) ℂ_[p]) ha hb => be_eq g hOk s2 hph a b ha hb

  have hsw : ∀ u v : MvPowerSeries (Fin 3) ℂ_[p], MvPowerSeries.constantCoeff u = 0 →
      MvPowerSeries.constantCoeff v = 0 →
      MvPowerSeries.subst ![u, v] (Formalism.L2.Th1.B.beW g.W s2) =
        MvPowerSeries.subst ![v, u] (Formalism.L2.Th1.B.beW g.W s2) := by
    intro u v hu hv
    conv_lhs => rw [← hsym]
    unfold Formalism.InvariantFactorPaths.G7.swap2
    rw [Formalism.G.LogP.subst2_subst _ (by simp) (by simp) (Formalism.G.LogP.hs2 hu hv),
      MvPowerSeries.subst_X (Formalism.G.LogP.hs2 hu hv), MvPowerSeries.subst_X (Formalism.G.LogP.hs2 hu hv)]
    rfl
  constructor
  · apply simeq_of_sub
    rw [hadd, hbe _ _ (cA 0 1) (cX 2), hbe _ _ (cX 0) (cX 2), hbe _ _ (cX 1) (cX 2)]
    convert hd1 using 2
    unfold Formalism.InvariantFactorPaths.G7.d1 Formalism.InvariantFactorPaths.G7.in3
    ring
  · apply simeq_of_sub
    have hψ : MvPowerSeries.HasSubst ![(MvPowerSeries.X 1 : MvPowerSeries (Fin 3) ℂ_[p]), MvPowerSeries.X 2,
        MvPowerSeries.X 0] := Formalism.G.LogP.hs3 (cX 1) (cX 2) (cX 0)
    have hR := (Formalism.InvariantFactorPaths.G7.Top.simeqRules ℂ_[p] (Fin 3)).2.2.2.2 (Fin 3) _ 0
      ![(MvPowerSeries.X 1 : MvPowerSeries (Fin 3) ℂ_[p]), MvPowerSeries.X 2, MvPowerSeries.X 0]
      (fun i => by fin_cases i <;> simp) (fun i => by fin_cases i <;> exact integral_X _) hd1
    rw [← MvPowerSeries.coe_substAlgHom hψ, map_zero, MvPowerSeries.coe_substAlgHom hψ] at hR
    rw [hadd, hbe _ _ (cX 0) (cA 1 2), hbe _ _ (cX 0) (cX 1), hbe _ _ (cX 0) (cX 2),
      hsw _ _ (cX 0) (cA 1 2), hsw _ _ (cX 0) (cX 1), hsw _ _ (cX 0) (cX 2)]
    convert hR using 2
    unfold Formalism.InvariantFactorPaths.G7.d1 Formalism.InvariantFactorPaths.G7.in3
    rw [← MvPowerSeries.coe_substAlgHom hψ, map_sub, map_sub, MvPowerSeries.coe_substAlgHom hψ,
      Formalism.G.LogP.subst2_subst _ (Formalism.L2.Th1.B.law_constantCoeff_subst2 _ hF _ _ (cX 0) (cX 1)) (cX 2) hψ,
      Formalism.G.LogP.subst2_subst _ (cX 0) (cX 2) hψ, Formalism.G.LogP.subst2_subst _ (cX 1) (cX 2) hψ,
      Formalism.G.LogP.subst2_subst _ (cX 0) (cX 1) hψ]
    simp only [MvPowerSeries.subst_X hψ]
    simp
    ring
end Formalism.L2.KerInert.Dict
