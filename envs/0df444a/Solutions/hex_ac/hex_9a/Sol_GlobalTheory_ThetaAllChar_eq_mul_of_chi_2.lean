-- Prove2me | solution 2 for GlobalTheory.ThetaAllChar.eq_mul_of_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:56.468908+00:00
-- url     : https://prove2.me/submissions/0eee7d31-cf98-4e3b-94a5-3558899202d2

import Mathlib
import Definitions.hex_ec.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtAndIsTheta
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalSymplecticPointsSelfAnnihilator
import Definitions.hex_c1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDescendPeriodicTrig
import Definitions.hex_72.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierCoeffMulCharConvAndHasDerivAt
import Definitions.hex_c1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanPeriodicIndepOfCovolumeOne
import Definitions.hex_86.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SetIntegralPosOfPeriodicNonneg
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Theorems.hex_00.hex_13.Thm_GlobalTheory_ThetaAllChar_chiR_laws
import Theorems.hex_4f.hex_94.Thm_GlobalTheory_ThetaAllChar_isTheta_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_5a.hex_a5.Thm_GlobalTheory_ThetaAllChar_chi_rat
import Theorems.hex_56.hex_19.Thm_GlobalTheory_ThetaAllChar_chi_zero
import Theorems.hex_2f.hex_86.Thm_GlobalTheory_ThetaAllChar_dHeisWord_add
import Theorems.hex_d8.hex_21.Thm_GlobalTheory_ThetaAllChar_dHeisWord_concat
import Theorems.hex_96.hex_8b.Thm_GlobalTheory_ThetaAllChar_dHeisWord_smul
import Theorems.hex_13.hex_ed.Thm_GlobalTheory_ThetaAllChar_hasDerivAt_and_isTheta
import Theorems.hex_3c.hex_42.Thm_GlobalTheory_ThetaAllChar_heisO_one_apply
import Theorems.hex_0f.hex_8e.Thm_GlobalTheory_ThetaAllChar_isExpChar_one
import Theorems.hex_cf.hex_cc.Thm_GlobalTheory_ThetaAllChar_isTheta_chi
import Theorems.hex_a5.hex_ca.Thm_GlobalTheory_ThetaAllChar_isTheta_dHeisWord
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ThetaAllChar_periodic_of_one
import Theorems.hex_f7.hex_01.Thm_GlobalTheory_WeilVacMove_isTheta_smul
import Theorems.hex_9e.hex_0f.Thm_GlobalTheory_WeilVacMove_isTheta_sub
import Theorems.hex_da.hex_03.Thm_GlobalTheory_exists_summation_kernel_periodic
import Theorems.hex_32.hex_3a.Thm_GlobalTheory_fourierCoeff_mul_char_conv_and_hasDerivAt
import Theorems.hex_e6.hex_e3.Thm_GlobalTheory_meanSquare_addFundamentalDomain_of_cocompact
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open scoped TensorProduct ContDiff Topology NNReal ENNReal
open GlobalTheory GlobalTheory.ThetaAllChar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.WeilVacMove GlobalTheory.IndefiniteRowSideFullHecke.RealDirectionThetaNonzero
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.ThetaAllChar
theorem _root_.solution (hψ : IsCharAF D.host.F ψ) {m : (WO S T → ℂ) →ₗ[ℂ] ℂ} (hm : IsThetaCont 1 S T m) {κ : ℂ}
    (hκ : ∀ γ ∈ ratL T S, m (chi ψ S T γ) = κ) {Φ : WO S T → ℂ} (hΦ : IsThetaFunO 1 S T Φ) : m Φ = κ * Φ 0 := by
  obtain ⟨h1, h2, h3, h4, h5, K, hK, hcov⟩ := GlobalTheory.AdelicMatrixLattice.lattice D T S
  have := h1
  have := h2
  have := h3
  have := h4
  have := h5
  have : BorelSpace (WO S T) := ⟨rfl⟩
  obtain ⟨⟨μ, 𝓕, hμ, h𝓕, -⟩, -⟩ :=
    GlobalTheory.meanSquare_addFundamentalDomain_of_cocompact (WO S T) (ratL T S) K hK hcov
  obtain ⟨hχc, hχadd, hχadd', hχ0, hχn, hχker⟩ := chiR_laws (S := S) (T := T) hψ
  have hE1 : IsExpChar (1 : AddChar (AF D.host.F) ℂ) := isExpChar_one

  let cf : (WO S T → ℂ) → ratL T S → ℂ := fun Ψ a => ∫ y in 𝓕, Ψ y * starRingEnd ℂ (chiR ψ S T a y) ∂μ
  let tr : Finset (ratL T S) → (ratL T S → ℂ) → (WO S T → ℂ) → WO S T → ℂ :=
    fun s c Ψ => ∑ a ∈ s, (c a * cf Ψ a) • chiR ψ S T a
  have tr_apply : ∀ s c Ψ x, tr s c Ψ x = ∑ a ∈ s, c a * (cf Ψ a * chiR ψ S T a x) := by
    intro s c Ψ x
    simp only [tr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have tr_theta : ∀ s c Ψ, IsThetaFunO 1 S T (tr s c Ψ) := fun s c Ψ =>
    isTheta_sum s _ fun a _ => isTheta_smul _ (isTheta_chi hψ a.2)
  have hper : ∀ Ψ, IsThetaFunO 1 S T Ψ → Continuous Ψ ∧ ∀ γ ∈ ratL T S, ∀ x, Ψ (γ + x) = Ψ x :=
    fun Ψ hΨ => ⟨hΨ.cont, periodic_of_one hΨ⟩

  have claws := fun (a : ratL T S) (Ψ : WO S T → ℂ) (hΨ : IsThetaFunO 1 S T Ψ) =>
    GlobalTheory.fourierCoeff_mul_char_conv_and_hasDerivAt (WO S T) (ratL T S) K hK hcov μ 𝓕 hμ h𝓕
      (chiR ψ S T a) (hχc a) (hχadd a) (hχn a) (fun γ hγ => chi_rat hψ a.2 hγ) Ψ (hper Ψ hΨ).1 (hper Ψ hΨ).2

  have tr_dHeis : ∀ s c (L : ℝ →+ WO S T), IsRealDir L → ∀ Ψ, IsThetaFunO 1 S T Ψ →
      dHeis 1 S T L (tr s c Ψ) = tr s c (dHeis 1 S T L Ψ) := by
    intro s c L hL Ψ hΨ
    have hd := hasDerivAt_and_isTheta hE1 hL hΨ
    funext x
    have hline : ∀ w, HasDerivAt (fun t : ℝ => Ψ (w + L t)) (dHeis 1 S T L Ψ w) 0 := by
      intro w
      have hw := hd.1 w
      simp only [heisO_one_apply] at hw
      exact hw
    have hsum : HasDerivAt (fun t : ℝ => tr s c Ψ (x + L t)) (tr s c (dHeis 1 S T L Ψ) x) 0 := by
      have hterm : ∀ a ∈ s, HasDerivAt (fun t : ℝ => c a * (cf Ψ a * chiR ψ S T a (x + L t)))
          (c a * (cf (dHeis 1 S T L Ψ) a * chiR ψ S T a x)) 0 := fun a _ =>
        ((claws a Ψ hΨ).2 L _ (hper _ hd.2).1 (hper _ hd.2).2 hline x).const_mul (c a)
      simp only [tr_apply]
      have hs' := HasDerivAt.sum hterm
      rw [Finset.sum_fn] at hs'
      exact hs'
    have e : (fun t : ℝ => heisO 1 S T (L t) (tr s c Ψ) x) = fun t => tr s c Ψ (x + L t) := by
      funext t
      rw [heisO_one_apply]
    show deriv (fun t : ℝ => heisO 1 S T (L t) (tr s c Ψ) x) 0 = _
    rw [e]
    exact hsum.deriv
  obtain ⟨V, hV, hVΦ⟩ := hΦ.level
  have hfix : ∀ u ∈ V, u.map (infPart D) = 0 → ∀ y, Φ (u + y) = Φ y := by
    intro u hu hu0 y
    have hy := congrFun (hVΦ u hu hu0) y
    rw [heisO_one_apply, add_comm] at hy
    exact hy

  have tr_level : ∀ s c, HasLevel 1 S T V (tr s c Φ) := by
    intro s c u hu hu0
    funext w
    rw [heisO_one_apply, tr_apply, tr_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconv := (claws a Φ hΦ).1 u
    simp only [hfix u hu hu0] at hconv
    have hconv' : cf Φ a * chiR ψ S T a u = cf Φ a := hconv
    rw [hχadd a w u]
    congr 1
    calc cf Φ a * (chiR ψ S T a w * chiR ψ S T a u) = chiR ψ S T a w * (cf Φ a * chiR ψ S T a u) := by ring
      _ = cf Φ a * chiR ψ S T a w := by rw [hconv']; ring
  obtain ⟨words, C, hw, hC⟩ := hm V hV
  have hbound : ∀ ε : ℝ, 0 < ε → ‖m Φ - κ * Φ 0‖ ≤ (C + ‖κ‖) * ε := by
    intro ε hε
    have hl : ∀ Ψ ∈ (Φ :: words.map fun M => dHeisWord 1 S T M Φ),
        Continuous Ψ ∧ ∀ γ ∈ ratL T S, ∀ x, Ψ (γ + x) = Ψ x := by
      intro Ψ hΨ
      rcases List.mem_cons.1 hΨ with rfl | hΨ
      · exact hper _ hΦ
      · obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hΨ
        exact hper _ (isTheta_dHeisWord hE1 (hw M hM) hΦ)
    obtain ⟨s, c, happ⟩ := GlobalTheory.exists_summation_kernel_periodic (WO S T) (ratL T S) K hK hcov (ratL T S)
      (chiR ψ S T) hχc hχadd hχadd' hχ0 hχn hχker μ 𝓕 hμ h𝓕 _ hl ε hε
    have tr_word : ∀ M : List (ℝ →+ WO S T), (∀ L ∈ M, IsRealDir L) → ∀ Ψ, IsThetaFunO 1 S T Ψ →
        dHeisWord 1 S T M (tr s c Ψ) = tr s c (dHeisWord 1 S T M Ψ) := by
      intro M
      induction M using List.reverseRecOn with
      | nil => intro _ Ψ _; rfl
      | append_singleton M L ih =>
        intro hML Ψ hΨ
        have hL : IsRealDir L := hML L (by simp)
        rw [dHeisWord_concat, dHeisWord_concat, tr_dHeis s c L hL Ψ hΨ,
          ih (fun L' h' => hML L' (by simp [h'])) _ (hasDerivAt_and_isTheta hE1 hL hΨ).2]
    have hRθ : IsThetaFunO 1 S T (Φ - tr s c Φ) := isTheta_sub hΦ (tr_theta s c Φ)
    have hRlev : HasLevel 1 S T V (Φ - tr s c Φ) := by
      intro u hu hu0
      funext w
      have a2 := congrFun (tr_level s c u hu hu0) w
      rw [heisO_one_apply] at a2
      rw [heisO_one_apply, Pi.sub_apply, Pi.sub_apply, a2, add_comm, hfix u hu hu0]
    have eR : Φ - tr s c Φ = Φ + (-1 : ℂ) • tr s c Φ := by
      rw [neg_one_smul, sub_eq_add_neg]
    have hRder : ∀ M ∈ words, ∀ w, ‖dHeisWord 1 S T M (Φ - tr s c Φ) w‖ ≤ ε := by
      intro M hM w
      have e : dHeisWord 1 S T M (Φ - tr s c Φ) = dHeisWord 1 S T M Φ - tr s c (dHeisWord 1 S T M Φ) := by
        rw [eR, dHeisWord_add hE1 (hw M hM) hΦ (isTheta_smul _ (tr_theta s c Φ)), dHeisWord_smul,
          tr_word M (hw M hM) Φ hΦ, neg_one_smul, ← sub_eq_add_neg]
      rw [e, Pi.sub_apply, tr_apply]
      exact happ _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨M, hM, rfl⟩)) w
    have hmR := hC _ hRθ hRlev ε hε.le hRder
    have h0 : ‖Φ 0 - tr s c Φ 0‖ ≤ ε := by
      rw [tr_apply]
      exact happ Φ List.mem_cons_self 0
    have hmT : m (tr s c Φ) = κ * tr s c Φ 0 := by
      rw [tr_apply]
      simp only [tr, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show chiR ψ S T a = chi ψ S T a from rfl, hκ _ a.2, chi_zero]
      ring
    have e2 : m Φ - κ * Φ 0 = m (Φ - tr s c Φ) - κ * (Φ 0 - tr s c Φ 0) := by
      rw [map_sub, hmT]
      ring
    rw [e2]
    calc ‖m (Φ - tr s c Φ) - κ * (Φ 0 - tr s c Φ 0)‖ ≤ ‖m (Φ - tr s c Φ)‖ + ‖κ‖ * ‖Φ 0 - tr s c Φ 0‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
      _ ≤ C * ε + ‖κ‖ * ε := by gcongr
      _ = (C + ‖κ‖) * ε := by ring

  have hz : ‖m Φ - κ * Φ 0‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖m Φ - κ * Φ 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hKpos : 0 < |C| + ‖κ‖ + 1 := by positivity
    have hb := hbound (‖m Φ - κ * Φ 0‖ / (2 * (|C| + ‖κ‖ + 1))) (by positivity)
    have hCle : C + ‖κ‖ ≤ |C| + ‖κ‖ + 1 := by linarith [le_abs_self C]
    have hmono : (C + ‖κ‖) * (‖m Φ - κ * Φ 0‖ / (2 * (|C| + ‖κ‖ + 1))) ≤
        (|C| + ‖κ‖ + 1) * (‖m Φ - κ * Φ 0‖ / (2 * (|C| + ‖κ‖ + 1))) := by
      gcongr
    have e : (|C| + ‖κ‖ + 1) * (‖m Φ - κ * Φ 0‖ / (2 * (|C| + ‖κ‖ + 1))) = ‖m Φ - κ * Φ 0‖ / 2 := by
      field_simp
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 hz)
end GlobalTheory.ThetaAllChar
