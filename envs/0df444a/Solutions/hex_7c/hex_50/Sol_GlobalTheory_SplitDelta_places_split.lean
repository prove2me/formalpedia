-- Prove2me | solution 1 for GlobalTheory.SplitDelta.places_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:47:16.336593+00:00
-- url     : https://prove2.me/submissions/db34a30a-fff4-4915-9134-9fe0c2f5b1a1

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_ba.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChangeOfSplittingPair
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_36.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlNeOfSplit
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_aa.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AnticyclotomicTwistRamifiedPlacesSplit
import Theorems.hex_30.hex_e6.Thm_GlobalTheory_SplitDelta_val_mul_lt_one_left
import Theorems.hex_59.hex_82.Thm_GlobalTheory_SplitDelta_val_div_eq_one
import Theorems.hex_1e.hex_a0.Thm_GlobalTheory_SplitDelta_fixes_of_wild
import Theorems.hex_18.hex_c3.Thm_GlobalTheory_SplitDelta_fix_cube_root
import Theorems.hex_45.hex_57.Thm_GlobalTheory_SplitDelta_exists_iterate_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_46.hex_93.Thm_GlobalTheory_AntiRamConj_cc_symm_algebraMap_host
import Theorems.hex_07.hex_79.Thm_GlobalTheory_AntiRamConj_conjAut_apply
import Theorems.hex_d0.hex_fa.Thm_GlobalTheory_AntiRamConj_host_conj_conj
import Theorems.hex_ab.hex_e6.Thm_GlobalTheory_AntiRamConj_isPlaceOver_moveVal
import Theorems.hex_e6.hex_b5.Thm_GlobalTheory_AntiRamConj_mem_moveVal
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.L2.Host (embLL0)
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitDelta
open GlobalTheory.AntiRamConj
namespace GlobalTheory.SplitDelta
theorem _root_.solution : ∀ (D : D7) (i : D.ntw.Tw), ∀ P ∈ D.ntw.pD i, Formalism.BasicNotions.IsSplitPl D.host P := by
  intro D i P hP
  by_contra hns
  have hcp : IsConjPl D.host P P := by
    intro x y hxy
    constructor
    · intro hx
      by_contra hy
      exact hns ⟨x, hx, fun y' hy' => by
        have : y' = y := Subtype.ext (hy'.trans hxy.symm)
        rw [this]; exact hy⟩
    · intro hy
      by_contra hx
      exact hns ⟨y, hy, fun x' hx' => by
        have : x' = x := Subtype.ext (hx'.trans (by rw [hxy, host_conj_conj]; rfl))
        rw [this]; exact hx⟩
  have hA : IsPlaceOver (D.nd.plOm.1 P) P := D.nd.plOm.2 P
  obtain ⟨p, hp, hp15, hpP⟩ : ∃ p : ℕ, p.Prime ∧ p % 15 = 1 ∧ ((p : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal := by
    have h := D.ntw.pD_eq i
    have hm : P ∈ (D.ntw.pD i : Set _) := hP
    rw [h] at hm
    split_ifs at hm
    · exact ⟨_, D.host.pde'_prime, D.host.pde_mod.2, hm⟩
    · exact ⟨_, D.host.pde_prime, D.host.pde_mod.1, hm⟩
  set A := D.nd.plOm.1 P with hA_def
  have hpv : A.valuation (p : D.nd.Om) < 1 := by
    have := (hA (p : 𝓞 D.host.E)).2 hpP
    simpa using this
  have h3u : ¬ A.valuation (3 : D.nd.Om) < 1 := by
    intro h3
    have e : (1 : D.nd.Om) = p - 3 * ((p / 3 : ℕ) : D.nd.Om) := by
      have h' : p = 3 * (p / 3) + 1 := by omega
      have := congrArg (Nat.cast : ℕ → D.nd.Om) h'
      push_cast at this
      linear_combination -this
    have h1 := Valuation.map_sub A.valuation (p : D.nd.Om) (3 * ((p / 3 : ℕ) : D.nd.Om))
    rw [← e, map_one] at h1
    have h2 : A.valuation (3 * ((p / 3 : ℕ) : D.nd.Om)) < 1 :=
      val_mul_lt_one_left A h3 ((A.valuation_le_one_iff _).2 (natCast_mem A _))
    exact absurd (lt_of_le_of_lt h1 (max_lt hpv h2)) (lt_irrefl _)
  have hcard := D.ntw.delta_15 i P hP A hA
  haveI : Finite ((Ine (F := D.host.E) A).map (D.ntw.delta i)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := ((Ine (F := D.host.E) A).map (D.ntw.delta i))) 3
    (by rw [hcard]; norm_num)
  obtain ⟨σ, hσ, hσx⟩ := Subgroup.mem_map.1 x.2
  have hord : orderOf (D.ntw.delta i σ) = 3 := by rw [hσx, Subgroup.orderOf_coe]; exact hx
  have hd3 : D.ntw.delta i σ ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
  have hd1 : D.ntw.delta i σ ≠ 1 := fun h => by rw [h, orderOf_one] at hord; norm_num at hord
  haveI : IsGalois D.host.E D.nd.Om := IsAlgClosure.isGalois _ _
  set K := (D.ntw.delta i).ker with hK_def
  have hfix : (IntermediateField.fixedField K).fixingSubgroup = K :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨K, K.isClosed_of_isOpen (D.ntw.delta_open i)⟩
  set L := IntermediateField.fixedField K with hL_def
  have memL : ∀ y, y ∈ L ↔ ∀ k ∈ K, k y = y := fun y => by
    rw [hL_def, IntermediateField.mem_fixedField_iff]
  have hσL : ∀ y ∈ L, σ y ∈ L := fun y hy => (memL _).2 fun k hk => by
    have hk' : σ⁻¹ * k * σ ∈ K := by
      rw [MonoidHom.mem_ker] at hk ⊢
      rw [map_mul, map_mul, hk, mul_one, map_inv, inv_mul_cancel]
    have h1 := (memL y).1 hy _ hk'
    have h2 : σ ((σ⁻¹ * k * σ) y) = σ y := by rw [h1]
    rw [← AlgEquiv.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, AlgEquiv.mul_apply] at h2
    exact h2
  have h3L : ∀ y ∈ L, σ (σ (σ y)) = y := fun y hy => by
    have hk : σ ^ 3 ∈ K := by rw [MonoidHom.mem_ker, map_pow, hd3]
    have := (memL y).1 hy _ hk
    simpa [pow_succ, AlgEquiv.mul_apply] using this
  have hσm : ∀ x, A.valuation (σ x) < 1 ↔ A.valuation x < 1 := valuation_apply_lt_one_iff hσ.1
  obtain ⟨z, hzL, hz0, hza⟩ : ∃ z ∈ L, z ≠ 0 ∧ ¬ A.valuation (σ z / z - 1) < 1 := by
    by_contra hall
    push_neg at hall
    have hfixσ := fixes_of_wild A σ.toRingEquiv hσm L.toSubfield hσL (fun y hy => h3L y hy) h3u
      (fun y hy hy0 => hall y hy hy0)
    have : σ ∈ K := by
      rw [← hfix]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy => hfixσ y hy
    exact hd1 this
  have hσz0 : σ z ≠ 0 := by simpa using hz0
  set a := σ z / z with ha_def
  have ha1 : A.valuation a = 1 := val_div_eq_one A σ.toRingEquiv hσm hz0 (n := 3) (by norm_num) (h3L z hzL)
  have hc : ∀ x : D.host.E, ∃ y : D.host.E,
      D.ntw.cc.symm (algebraMap D.host.E D.nd.Om x) = algebraMap D.host.E D.nd.Om y :=
    fun x => ⟨_, cc_symm_algebraMap_host D x⟩
  set σ' := conjAut D.ntw.cc hc σ with hσ'_def
  have hδ' : D.ntw.delta i σ' = (D.ntw.delta i σ)⁻¹ := D.ntw.delta_anti i σ σ' (conjAut_apply _ hc σ)
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isPlaceOver (isPlaceOver_moveVal D hcp hA) hA
  let τ : D.nd.Om ≃+* D.nd.Om := D.ntw.cc.trans g.toRingEquiv
  have hτ : ∀ x, τ x = g (D.ntw.cc x) := fun _ => rfl
  have hτA : ∀ x, τ x ∈ A ↔ x ∈ A := fun x => by
    have h1 := (ValuationSubring.smul_mem_pointwise_smul_iff (g := g) (S := moveVal D.ntw.cc A) (x := D.ntw.cc x))
    rw [hg, AlgEquiv.smul_def] at h1
    rw [hτ, h1, mem_moveVal, RingEquiv.symm_apply_apply]
  have hτm : ∀ x, A.valuation (τ x) < 1 ↔ A.valuation x < 1 := fun x => by
    rw [valuation_lt_one_iff', valuation_lt_one_iff', hτA, ← map_inv₀, hτA, map_eq_zero_iff _ τ.injective]
  set w := τ.symm z with hw_def
  have hτw : τ w = z := τ.apply_symm_apply z
  have hw0 : w ≠ 0 := fun h => hz0 (by rw [← hτw, h, map_zero])
  have hρ : τ (σ w) = σ (σ z) := by
    have hk : (σ * σ)⁻¹ * (g * σ' * g⁻¹) ∈ K := by
      rw [MonoidHom.mem_ker]
      simp only [map_mul, map_inv, hδ']
      rw [mul_comm (D.ntw.delta i g), mul_inv_cancel_right, ← mul_inv, ← sq, ← pow_succ, hd3, inv_one]
    have h1 := (memL z).1 hzL _ hk
    have h2 : (σ * σ) (((σ * σ)⁻¹ * (g * σ' * g⁻¹)) z) = (σ * σ) z := by rw [h1]
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at h2
    exact h2
  haveI : CharZero D.nd.Om := charZero_of_injective_algebraMap (algebraMap D.host.E D.nd.Om).injective
  have hIntW : IsIntegral ℚ w := by
    haveI : Algebra.IsAlgebraic D.host.E D.nd.Om := IsAlgClosure.isAlgebraic
    haveI : Algebra.IsAlgebraic ℚ D.nd.Om := Algebra.IsAlgebraic.trans ℚ D.host.E D.nd.Om
    exact (Algebra.IsAlgebraic.isAlgebraic w).isIntegral
  obtain ⟨n, hn, hnw⟩ := exists_iterate_eq τ hIntW
  have hwz : A.valuation (z / w) = 1 := by
    have := val_div_eq_one A τ hτm hw0 hn hnw
    rwa [hτw] at this
  set r := w / z with hr_def
  have hr1 : A.valuation r = 1 := by
    rw [hr_def, ← inv_div, map_inv₀, hwz, inv_one]
  have hr0 : r ≠ 0 := div_ne_zero hw0 hz0
  have hσr : A.valuation (σ r - r) < 1 := hσ.2 r (le_of_eq hr1)
  have hw : w = z * r := by rw [hr_def]; field_simp
  have hba : A.valuation (σ w / w - a) < 1 := by
    have e : σ w / w - a = a * (σ r - r) * r⁻¹ := by
      rw [hw, map_mul, ha_def]; field_simp
    rw [e, map_mul, map_mul, ha1, one_mul, map_inv₀, hr1, inv_one, mul_one]
    exact hσr
  have hτb : τ (σ w / w) = σ a * a := by
    rw [map_div₀, hρ, hτw, ha_def, map_div₀]
    have : σ (σ z) ≠ 0 := by simpa using hσz0
    field_simp
  have hσa : A.valuation (σ a - a) < 1 := hσ.2 a (le_of_eq ha1)
  have hdec1 : ∀ y, A.valuation y ≤ 1 → A.valuation (σ y) ≤ 1 := fun y hy => by
    rw [ValuationSubring.valuation_le_one_iff] at hy ⊢
    exact (apply_mem_iff_of_mem_Dec hσ.1 y).2 hy
  have hσa1 : A.valuation (σ a) ≤ 1 := hdec1 a (le_of_eq ha1)
  have hσσa1 : A.valuation (σ (σ a)) ≤ 1 := hdec1 _ hσa1
  have hσσa : A.valuation (σ (σ a) - σ a) < 1 := hσ.2 _ hσa1
  have hprod : a * σ a * σ (σ a) = 1 := by
    have h3 := h3L z hzL
    rw [ha_def]
    simp only [map_div₀]
    rw [h3]
    have : σ (σ z) ≠ 0 := by simpa using hσz0
    field_simp
  have ha3 : A.valuation (a ^ 3 - 1) < 1 := by
    have e : a ^ 3 - 1 = (a * a) * ((a - σ a) + (σ a - σ (σ a))) + (a * σ (σ a)) * (a - σ a) := by
      linear_combination hprod
    have h1 : A.valuation (a - σ a) < 1 := by rw [Valuation.map_sub_swap]; exact hσa
    have h2 : A.valuation (σ a - σ (σ a)) < 1 := by rw [Valuation.map_sub_swap]; exact hσσa
    have haa : A.valuation (a * a) ≤ 1 := by rw [map_mul, ha1, one_mul]
    have haσ : A.valuation (a * σ (σ a)) ≤ 1 := by rw [map_mul, ha1, one_mul]; exact hσσa1
    rw [e, mul_comm (a * a), mul_comm (a * σ (σ a))]
    exact Valuation.map_add_lt _ (val_mul_lt_one_left A (Valuation.map_add_lt _ h1 h2) haa)
      (val_mul_lt_one_left A h1 haσ)
  have hτa := fix_cube_root A τ hτm hp (by omega) hpv (le_of_eq ha1) ha3
  have hfin : A.valuation (a * (a - 1)) < 1 := by
    have e : a * (a - 1) = -((σ a - a) * a) + τ (σ w / w - a) + (τ a - a) := by
      rw [map_sub, hτb]; ring
    rw [e]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ((hτm _).2 hba)) hτa
    rw [Valuation.map_neg]
    exact val_mul_lt_one_left A hσa (le_of_eq ha1)
  rw [map_mul, ha1, one_mul] at hfin
  exact hza hfin
end GlobalTheory.SplitDelta
