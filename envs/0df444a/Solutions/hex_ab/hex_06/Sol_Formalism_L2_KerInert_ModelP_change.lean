-- Prove2me | solution 1 for Formalism.L2.KerInert.ModelP.change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:36.080858+00:00
-- url     : https://prove2.me/submissions/2f994ede-9118-4a63-a9ba-de5858327338

import Mathlib
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_2a.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoAll
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Theorems.hex_38.hex_a5.Thm_Formalism_L2_KerInert_MC_phi_cc
import Theorems.hex_43.hex_a5.Thm_Formalism_L2_KerInert_MC_phi_coeff_one
import Theorems.hex_21.hex_63.Thm_P2M_Formalism_L2_KerInert_MC_subst_C__b914c0e20918
import Theorems.hex_ca.hex_d9.Thm_Formalism_L2_KerInert_MC_log_phi
import Theorems.hex_a4.hex_1b.Thm_Formalism_L2_KerInert_MC_exp_eq
import Theorems.hex_d4.hex_8a.Thm_Formalism_L2_KerInert_MC_intPS_phi
import Theorems.hex_0a.hex_7d.Thm_Formalism_L2_KerInert_ModelP_nmul
import Theorems.hex_d7.hex_d1.Thm_Formalism_L2_KerInert_ModelP_coeffIn_g
import Theorems.hex_6b.hex_66.Thm_Formalism_L2_KerInert_ModelP_g_W_eq
import Theorems.hex_5f.hex_55.Thm_Formalism_L2_KerInert_ModelP_vc_pair
import Theorems.hex_52.hex_42.Thm_Formalism_L2_KerInert_ModelP_cc_subst_keep
import Theorems.hex_0d.hex_a6.Thm_Formalism_L2_KerInert_ModelP_ePhi1_X
import Theorems.hex_4a.hex_77.Thm_Formalism_L2_KerInert_ModelP_sCf
import Theorems.hex_4f.hex_01.Thm_Formalism_L2_KerInert_ModelP_sCX
import Theorems.hex_ca.hex_a4.Thm_Formalism_L2_KerInert_ModelP_mvC_eq
import Theorems.hex_8f.hex_86.Thm_Formalism_L2_KerInert_ModelP_hs1
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_97.hex_26.Thm_Formalism_L2_KerInert_Dict_formal_exponential_agree
import Theorems.hex_b6.hex_d6.Thm_Formalism_L2_KerInert_Dict_formal_logarithm_agree
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_16.hex_0b.Thm_Formalism_L2_Th1_A_expSpec
import Theorems.hex_c4.hex_02.Thm_Formalism_L2_Th1_A_logSpec
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a8.hex_96.Thm_Formalism_L2_Th1_C_Pts_intMv_of_intPS
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_67.hex_1d.Thm_Formalism_MainNotions_ShortIntervalPrimes_zero_ne_one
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
import Theorems.hex_ee.hex_b3.Thm_P2M_PI_FglShared_expMv_add__f0eb8b5a05d0
import Theorems.hex_e8.hex_c0.Thm_PI_ExpIntWProof_Key_Fx_add
import Theorems.hex_91.hex_c9.Thm_PI_FglShared_constantCoeff_logS
import Theorems.hex_e0.hex_8f.Thm_PI_FglShared_expMv_logS
import Theorems.hex_83.hex_84.Thm_PI_FglShared_logS_eq_subst
import Theorems.hex_00.hex_8e.Thm_PI_RayBoundIQW_HData_le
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
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ModelP
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.L2.Th1.A
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.ModelP
theorem _root_.solution (h5 : 5 ≤ p) (g g' : G1 p) (hOk : g.Ok) (hOk' : g'.Ok) (hl : g'.lam = g.lam) (hL : g'.abelian₂ = g.abelian₂)
    (hE1 : constantCoeff (ePhi1 g.lam g.abelian₂ g.C g.wq) = 1)
    (hE1' : constantCoeff (ePhi1 g'.lam g'.abelian₂ g'.C g'.wq) = 1) :
    ∃ φ : PowerSeries ℂ_[p], constantCoeff φ = 0 ∧ IntegralMv (φ : MvPowerSeries Unit ℂ_[p]) ∧
      (∀ (σ : Type) (y : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff y = 0 → ∀ c : ℂ_[p],
          PowerSeries.subst (g.mulBy c y) φ = g'.mulBy c (PowerSeries.subst y φ)) ∧
      (∀ (σ : Type) (a b : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff a = 0 →
          MvPowerSeries.constantCoeff b = 0 →
          PowerSeries.subst (g.add a b) φ = g'.add (PowerSeries.subst a φ) (PowerSeries.subst b φ)) ∧
      ∃ h : PowerSeries ℂ_[p], constantCoeff h = 0 ∧ IntegralMv (expMv (h : MvPowerSeries Unit ℂ_[p])) ∧
        PowerSeries.subst φ g'.ph = g.ph + h := by
  set C21 := g'.C * g.C⁻¹ with hC21
  have hW : g'.W = C21 • g.W := g_W_eq g' g hl hL
  obtain ⟨hu, hui, hr, hs, ht⟩ := vc_pair h5 g' g hOk' hOk hl hL
  set u : ℂ_[p] := ((C21.u : ℂ_[p]ˣ) : ℂ_[p]) with hu_def
  set φ : PowerSeries ℂ_[p] := Formalism.L2.KerInert.MC.phi g.W C21 with hφ_def
  have hφ0 : constantCoeff φ = 0 := Formalism.L2.KerInert.MC.phi_cc g.W C21
  have hφ1 : coeff 1 φ = u := Formalism.L2.KerInert.MC.phi_coeff_one g.W C21
  have hφI' : Formalism.L2.Th1.C.IntPS (RB p) φ :=
    Formalism.L2.KerInert.MC.intPS_phi g.W (coeffIn_g g hOk) C21 hu.le hr hs ht
  have hφI : IntegralMv (φ : MvPowerSeries Unit ℂ_[p]) := fun n => Formalism.L2.Th1.C.Pts.intMv_of_intPS hφI' n
  have hlg : g.l = logSer g.W := Formalism.L2.KerInert.Dict.formal_logarithm_agree p g.W g.wq hOk.2.1
  have hlg' : g'.l = logSer g'.W := Formalism.L2.KerInert.Dict.formal_logarithm_agree p g'.W g'.wq hOk'.2.1
  have hexg : g.ex = expSer g.W := Formalism.L2.KerInert.Dict.formal_exponential_agree p g hOk
  have hexg' : g'.ex = expSer g'.W := Formalism.L2.KerInert.Dict.formal_exponential_agree p g' hOk'
  have hl0 : constantCoeff (logSer g.W) = 0 := (logSpec ℂ_[p] g.W).1
  have hl0' : constantCoeff (logSer g'.W) = 0 := (logSpec ℂ_[p] g'.W).1
  have he0 : constantCoeff (expSer g.W) = 0 := (expSpec ℂ_[p] g.W).1
  have he0' : constantCoeff (expSer g'.W) = 0 := (expSpec ℂ_[p] g'.W).1

  have hlog : PowerSeries.subst φ (logSer g'.W) = PowerSeries.C u * logSer g.W := by
    rw [hW]; exact Formalism.L2.KerInert.MC.log_phi g.W C21

  have hCX : constantCoeff (PowerSeries.C u * X : PowerSeries ℂ_[p]) = 0 := by simp
  have hCXi : constantCoeff (PowerSeries.C (((C21.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * X : PowerSeries ℂ_[p]) = 0 := by simp
  have hinner : PowerSeries.subst (PowerSeries.C u * X : PowerSeries ℂ_[p])
      (PowerSeries.C (((C21.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * X : PowerSeries ℂ_[p]) = X := by
    rw [sCX _ hCX, mvC_eq, ← mul_assoc, ← map_mul]
    rw [show (((C21.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * u = 1 from Units.inv_mul C21.u]
    simp
  have hexp : PowerSeries.subst (expSer g.W) φ = PowerSeries.subst (PowerSeries.C u * X : PowerSeries ℂ_[p]) (expSer g'.W) := by
    have he := Formalism.L2.KerInert.MC.exp_eq g.W C21
    rw [← hW] at he
    have h1 : constantCoeff (PowerSeries.subst (PowerSeries.C (((C21.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * X : PowerSeries ℂ_[p]) (expSer g.W)) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hCXi _ he0
    rw [he, PowerSeries.subst_comp_subst_apply (hs1 h1) (hs1 hCX),
      PowerSeries.subst_comp_subst_apply (hs1 hCXi) (hs1 hCX), hinner, PowerSeries.X_subst]

  have hpt : ∀ (σ : Type) (s : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff s = 0 →
      PowerSeries.subst (PowerSeries.subst s g.ex) φ = PowerSeries.subst (MvPowerSeries.C u * s) g'.ex := by
    intro σ s hs
    rw [hexg, hexg', ← PowerSeries.subst_comp_subst_apply (hs1 he0) (hs0 hs), hexp,
      PowerSeries.subst_comp_subst_apply (hs1 hCX) (hs0 hs), sCX s hs]
  have hlgs : ∀ (σ : Type) (y : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff y = 0 →
      PowerSeries.subst (PowerSeries.subst y φ) g'.l = MvPowerSeries.C u * PowerSeries.subst y g.l := by
    intro σ y hy
    rw [hlg', hlg, ← PowerSeries.subst_comp_subst_apply (hs1 hφ0) (hs0 hy), hlog, sCf y hy]
  have hlgcc : ∀ (σ : Type) (y : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff y = 0 →
      MvPowerSeries.constantCoeff (PowerSeries.subst y g.l) = 0 := by
    intro σ y hy
    rw [hlg]; exact PowerSeries.constantCoeff_subst_eq_zero hy _ hl0
  have hφy : ∀ (σ : Type) (y : MvPowerSeries σ ℂ_[p]), MvPowerSeries.constantCoeff y = 0 →
      MvPowerSeries.constantCoeff (PowerSeries.subst y φ) = 0 :=
    fun σ y hy => PowerSeries.constantCoeff_subst_eq_zero hy _ hφ0
  refine ⟨φ, hφ0, hφI, ?_, ?_, ?_⟩
  · intro σ y hy c
    have hs : MvPowerSeries.constantCoeff (MvPowerSeries.C c * PowerSeries.subst y g.l) = 0 := by
      rw [map_mul, hlgcc σ y hy, mul_zero]
    unfold G1.mulBy G1.pt G1.lg
    rw [hpt σ _ hs, hlgs σ y hy]
    congr 1
    ring
  · intro σ a b ha hb
    have hs : MvPowerSeries.constantCoeff (PowerSeries.subst a g.l + PowerSeries.subst b g.l) = 0 := by
      rw [map_add, hlgcc σ a ha, hlgcc σ b hb, add_zero]
    unfold G1.add G1.pt G1.lg
    rw [hpt σ _ hs, hlgs σ a ha, hlgs σ b hb]
    congr 1
    ring
  · set ε : ℂ_[p] := ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hε
    set ε' : ℂ_[p] := ((g'.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hε'
    have hu0 : u ≠ 0 := Units.ne_zero _
    have hε0 : ε ≠ 0 := Units.ne_zero _
    have hε0' : ε' ≠ 0 := Units.ne_zero _
    have hCC : g'.C = C21 * g.C := by rw [hC21, inv_mul_cancel_right]
    have hεε : ε' * u = ε := by
      have e : ((g'.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * ((C21.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) := by
        rw [hCC]
        show (((C21.u * g.C.u)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = _
        rw [mul_inv_rev, Units.val_mul]
      rw [hε', e, mul_assoc, hu_def, Units.inv_mul, mul_one]
    have hεi : u * ε⁻¹ = ε'⁻¹ := by
      rw [← hεε]; field_simp
    have hA0 : constantCoeff (PowerSeries.C ε' * logSer g'.W) = 0 := by simp [hl0']
    have hin : PowerSeries.subst φ (PowerSeries.C ε' * logSer g'.W) = PowerSeries.C ε * logSer g.W := by
      rw [sCf φ hφ0, hlog, mvC_eq, ← mul_assoc, ← map_mul, hεε]
    have hFgg : PowerSeries.subst φ (Fg g') = Fg g := by
      show PowerSeries.subst φ (PowerSeries.subst (PowerSeries.C ε' * logSer g'.W) (sgSer g'.lam g'.abelian₂)) =
        PowerSeries.subst (PowerSeries.C ε * logSer g.W) (sgSer g.lam g.abelian₂)
      rw [hl, hL, PowerSeries.subst_comp_subst_apply (hs1 hA0) (hs1 hφ0), hin]
    have hcc : constantCoeff (Fg g') = constantCoeff (Fg g) := by rw [← hFgg, cc_subst_keep hφ0]
    set E := ePhi1 g.lam g.abelian₂ g.C g.wq with hE
    set E' := ePhi1 g'.lam g'.abelian₂ g'.C g'.wq with hE'
    have hX : (X : PowerSeries ℂ_[p]) * E = PowerSeries.C (ε⁻¹) * (Fg g - PowerSeries.C (constantCoeff (Fg g))) :=
      ePhi1_X g hOk
    have hX' : (X : PowerSeries ℂ_[p]) * E' =
        PowerSeries.C (ε'⁻¹) * (Fg g' - PowerSeries.C (constantCoeff (Fg g'))) := ePhi1_X g' hOk'
    set Es : PowerSeries ℂ_[p] := PowerSeries.subst φ E' with hEs
    have hkey : φ * Es = PowerSeries.C u * ((X : PowerSeries ℂ_[p]) * E) := by
      have e1 : PowerSeries.subst φ ((X : PowerSeries ℂ_[p]) * E') = φ * Es := by
        rw [PowerSeries.subst_mul (hs1 hφ0), PowerSeries.subst_X (hs1 hφ0)]
      rw [← e1, hX', PowerSeries.subst_mul (hs1 hφ0), Formalism.L2.KerInert.MC.subst_C' hφ0,
        PowerSeries.subst_sub (hs1 hφ0), hFgg, Formalism.L2.KerInert.MC.subst_C' hφ0, hcc, hX, ← mul_assoc, ← map_mul, hεi]
    set q : PowerSeries ℂ_[p] := PowerSeries.mk fun n => coeff (n + 1) φ with hq
    have hφq : φ = (X : PowerSeries ℂ_[p]) * q := by
      have e := PowerSeries.eq_X_mul_shift_add_const φ
      rw [hφ0, map_zero, add_zero] at e
      exact e
    have hqE : q * Es = PowerSeries.C u * E := by
      have e : (X : PowerSeries ℂ_[p]) * (q * Es) = X * (PowerSeries.C u * E) := by
        rw [← mul_assoc, ← hφq, hkey]; ring
      exact mul_left_cancel₀ PowerSeries.X_ne_zero e
    set Q : PowerSeries ℂ_[p] := PowerSeries.C (((C21.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * q with hQ
    have hQE : Q * Es = E := by
      rw [hQ, mul_assoc, hqE, ← mul_assoc, ← map_mul,
        show (((C21.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) * u = 1 from Units.inv_mul C21.u, map_one, one_mul]
    have hQI' : Formalism.L2.Th1.C.IntPS (RB p) Q := by
      intro n
      rw [hQ, coeff_C_mul, hq, coeff_mk]
      exact nmul hui.le (hφI' (n + 1))
    have hQI : IntegralMv (Q : MvPowerSeries Unit ℂ_[p]) := fun n => Formalism.L2.Th1.C.Pts.intMv_of_intPS hQI' n
    have hEs1 : constantCoeff Es = 1 := by rw [hEs, cc_subst_keep hφ0, hE1']
    have hsub1 : PowerSeries.subst φ (E' - 1) = Es - 1 := by
      rw [← PowerSeries.coe_substAlgHom (hs1 hφ0), map_sub, map_one, PowerSeries.coe_substAlgHom (hs1 hφ0)]
    have hE'0 : MvPowerSeries.constantCoeff (E' - 1 : MvPowerSeries Unit ℂ_[p]) = 0 := by
      rw [map_sub, map_one]; exact sub_eq_zero.2 hE1'
    have hlogs : PowerSeries.subst φ (logMv E') = logMv Es := by
      show PowerSeries.subst φ (PI.FglShared.logS (E' : MvPowerSeries Unit ℂ_[p])) =
        PI.FglShared.logS (Es : MvPowerSeries Unit ℂ_[p])
      rw [PI.FglShared.logS_eq_subst (by exact hE1'), PI.FglShared.logS_eq_subst (by exact hEs1),
        PowerSeries.subst_comp_subst_apply (hs0 hE'0) (hs1 hφ0), hsub1]
    set h : PowerSeries ℂ_[p] := PowerSeries.subst φ g'.ph - g.ph with hh_def
    have hh : h = logMv E - logMv Es := by
      rw [hh_def]
      unfold G1.ph
      rw [← hE, ← hE', ← PowerSeries.coe_substAlgHom (hs1 hφ0), map_neg, PowerSeries.coe_substAlgHom (hs1 hφ0), hlogs]
      ring
    have hcch : constantCoeff h = 0 := by
      rw [hh, map_sub]
      have a1 := PI.FglShared.constantCoeff_logS (E : MvPowerSeries Unit ℂ_[p])
      have a2 := PI.FglShared.constantCoeff_logS (Es : MvPowerSeries Unit ℂ_[p])
      rw [show constantCoeff (logMv E) = 0 from a1, show constantCoeff (logMv Es) = 0 from a2, sub_zero]
    have hEs0 : Es ≠ 0 := by
      intro h0; rw [h0, map_zero] at hEs1; exact zero_ne_one hEs1
    have hexph : (PI.FglPhSplit.expMv (h : MvPowerSeries Unit ℂ_[p]) : PowerSeries ℂ_[p]) = Q := by
      have e1 := PI.FglShared.expMv_add' (f := (h : MvPowerSeries Unit ℂ_[p]))
        (g := PI.FglShared.logS (Es : MvPowerSeries Unit ℂ_[p])) (by exact hcch)
        (PI.FglShared.constantCoeff_logS _)
      rw [show (h : MvPowerSeries Unit ℂ_[p]) + PI.FglShared.logS (Es : MvPowerSeries Unit ℂ_[p]) =
          PI.FglShared.logS (E : MvPowerSeries Unit ℂ_[p]) by rw [hh]; show logMv E - logMv Es + logMv Es = logMv E; ring,
        PI.FglShared.expMv_logS (by exact hE1), PI.FglShared.expMv_logS (by exact hEs1)] at e1
      have e2 : (PI.FglPhSplit.expMv (h : MvPowerSeries Unit ℂ_[p]) : PowerSeries ℂ_[p]) * Es = Q * Es := by
        rw [hQE]; exact e1.symm
      exact mul_right_cancel₀ hEs0 e2
    refine ⟨h, hcch, ?_, ?_⟩
    · show IntegralMv (PI.FglPhSplit.expMv (h : MvPowerSeries Unit ℂ_[p]))
      rw [hexph]; exact hQI
    · rw [hh_def]; ring
end Formalism.L2.KerInert.ModelP
