-- Prove2me | solution 1 for GlobalTheory.ArchRec.FockCoef.coef_of_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:58:35.235971+00:00
-- url     : https://prove2.me/submissions/a4703cb5-c00b-4538-917c-619b4dfad67e

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_43.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalFockIntertwinerRealPlaceOfCoverContra
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEq
import Definitions.hex_77.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticOnNhdOrbitPol
import Definitions.hex_52.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembers
import Definitions.hex_7e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartan
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsMatrixCoefficientsEqFockRepresentatio
import Theorems.hex_2f.hex_4e.Thm_GlobalTheory_ArchRec_FockCoef_family_eq_zero
import Theorems.hex_8b.hex_70.Thm_GlobalTheory_ArchRec_FockCoef_phiFr_mul
import Theorems.hex_a5.hex_90.Thm_GlobalTheory_ArchRec_FockCoef_phiFr_one
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_ArchRec_FockCoef_phiFr_exp
import Theorems.hex_06.hex_43.Thm_GlobalTheory_ArchRec_FockCoef_phiFr_mem
import Theorems.hex_12.hex_f3.Thm_GlobalTheory_ArchRec_FockCoef_phiFr_lie
import Theorems.hex_77.hex_70.Thm_GlobalTheory_ArchRec_FockCoef_inner_fock
import Theorems.hex_a6.hex_16.Thm_GlobalTheory_ArchRec_FockCoef_ip_sq_le
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_72.hex_54.Thm_Formalism_L2_DIV_FirstCols_isom
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_06.hex_b3.Thm_GlobalTheory_CoverExp_closure_expt_eq_top_and_cartan
import Theorems.hex_85.hex_17.Thm_GlobalTheory_CoverExp_sq_expt
import Theorems.hex_4d.hex_38.Thm_GlobalTheory_FockAlg_analyticOnNhd_orbit_pol
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_80.hex_c2.Thm_GlobalTheory_FockEmbExp_emb_expt_left
import Theorems.hex_9e.hex_0c.Thm_GlobalTheory_FockEmbExp_fock_derived
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_FockEmbExp_left_mem
import Theorems.hex_94.hex_09.Thm_GlobalTheory_FockEmbExp_smul_mem
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_56.hex_de.Thm_GlobalTheory_OrbitAnalytic_bound_of_analyticAt
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_RealPar_BlockOrd_cov_mem
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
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


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
namespace GlobalTheory.ArchRec.FockCoef
section Phi
variable {p q n : ℕ} {G fr : Mn n} {ε : Fin n → Bool} (br : Bool) {e : Ix p q ≃ Fin n}
end Phi
section Fock
variable {p q r s : ℕ} {T₀ : GrpData (p * r + q * s) (p * s + q * r)} {T₁ : GrpData p q} {T₂ : GrpData r s}
  (F : FockData T₀ T₁ T₂)
end Fock
section Hilbert
variable {ι Z : Type} {n : ℕ} {G : Mn n} {A : Mn n → (Z → ℂ) → (Z → ℂ)} {pt : MvPolynomial ι ℂ → (Z → ℂ)}
  {ip : (Z → ℂ) → (Z → ℂ) → ℂ} {Θ : Submodule ℂ (Z → ℂ)}
private theorem hasDerivAt_fockData_expt_smul {p q r s : ℕ} {T₀ : GrpData (p * r + q * s) (p * s + q * r)} {T₁ : GrpData p q}
    {T₂ : GrpData r s} (F : FockData T₀ T₁ T₂) {Y : Mat p q} (hY : Y ∈ upq p q) (w : Pol p q r s) (t : ℝ) :
    HasDerivAt (fun x : ℝ => F.π (T₁.expt (x • Y), 1) (F.ι w))
      (F.π (T₁.expt (t • Y), 1) (F.ι (fockAct1 p q r s Y w))) t := by
  obtain ⟨-, hder, -⟩ := GlobalTheory.FockEmbExp.fock_derived p q r s T₀ T₁ T₂ F
  have hmul : ∀ s t : ℝ, F.π (T₁.expt ((s + t) • Y), 1) = F.π (T₁.expt (s • Y), 1) * F.π (T₁.expt (t • Y), 1) := by
    intro s t
    rw [T₁.expt_add Y hY, ← map_mul, Prod.mk_mul_mk, mul_one]
  have h1' : HasDerivAt (fun x : ℝ => F.π (T₁.expt (x • Y), 1) (F.ι w)) (F.ι (fockAct1 p q r s Y w)) (t - t) := by
    rw [sub_self]
    exact hder Y hY w
  have h2 := ((F.π (T₁.expt (t • Y), 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (h1'.comp_sub_const t t)
  have hfun : (fun x : ℝ => F.π (T₁.expt (x • Y), 1) (F.ι w)) = fun x => F.π (T₁.expt (t • Y), 1)
      (F.π (T₁.expt ((x - t) • Y), 1) (F.ι w)) := by
    funext x
    have hx : t + (x - t) = x := by ring
    rw [← ContinuousLinearMap.mul_apply, ← hmul, hx]
  rw [hfun]
  exact h2
end Hilbert
end GlobalTheory.ArchRec.FockCoef
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.FockCoef
namespace GlobalTheory.ArchRec.FockCoef
theorem _root_.solution : ∀ (p q r s n : ℕ) (T₀ : GrpData (p * r + q * s) (p * s + q * r)) (T₁ : GrpData p q) (T₂ : GrpData r s) (F : FockData T₀ T₁ T₂) (ι Z : Type) (G fr : Mn n) (ε : Fin n → Bool) (br : Bool) (e : Ix p q ≃ Fin n) (A : Mn n → (Z → ℂ) → (Z → ℂ)) (pt : MvPolynomial ι ℂ → (Z → ℂ)) (ip : (Z → ℂ) → (Z → ℂ) → ℂ) (Θ : Submodule ℂ (Z → ℂ)) (κ : MvPolynomial ι ℂ ≃ₗ[ℂ] Pol p q r s) (c : ℚ) (m : ℤ) (N : ℝ), 1 ≤ p + q → IsUnit fr → frᴴ * Formalism.REAL.Jm ε * fr = G → SignCompat ε e → (m : ℚ) = 2 * c → Side A pt κ (phiFr fr br e) c (fockAct1 p q r s) → L2UnitaryRepresentationData G A pt ip Θ → Fischer pt ip κ N → Coef F A pt ip κ (phiFr fr br e) m N := by
  intro p q r s n T₀ T₁ T₂ F ι Z G fr ε br e A pt ip Θ κ c m N hpq hfr hG hs hm hS hL hF
  have hip : ∀ P Q, ip (pt P) (pt Q) = (N : ℂ) * ⟪F.ι (κ Q), F.ι (κ P)⟫_ℂ := fun P Q => by
    rw [hF.2, ← inner_fock F]
  refine ⟨hF.1, hip, ?_⟩
  intro g P Q
  obtain ⟨hgen, -⟩ := GlobalTheory.CoverExp.closure_expt_eq_top_and_cartan p q hpq T₁
  have hUJ : ∀ x : T₁.G, ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)ᴴ * TH.Jm p q * ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)
      = TH.Jm p q := by
    intro x
    have h : Formalism.UG.cT (starRingEnd ℂ) ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q) * Formalism.UG.Jpq p q *
        ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q) = Formalism.UG.Jpq p q := T₁.cov_mem x
    have hc : Formalism.UG.cT (starRingEnd ℂ) ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q) =
        ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)ᴴ := by
      unfold Formalism.UG.cT
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hc] at h
    unfold TH.Jm
    exact h
  have hmemU : ∀ x : T₁.G, phiFr fr br e ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q) ∈ Formalism.QuantumDeterminants.UH G :=
    fun x => phiFr_mem br hfr hG hs (hUJ x)
  have hmC : (m : ℂ) = 2 * (c : ℂ) := by
    have := congrArg (fun y : ℚ => (y : ℂ)) hm
    push_cast at this
    exact this
  let aY : Mat p q → MvPolynomial ι ℂ → MvPolynomial ι ℂ := fun Y P' =>
    κ.symm (fockAct1 p q r s Y (κ P') + ((c : ℂ) * Y.trace) • κ P')
  let D : T₁.G → MvPolynomial ι ℂ → ℂ := fun x P' =>
    ip (A (phiFr fr br e ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)) (pt P')) (pt Q) -
      (N : ℂ) * ((T₁.sq x : ℂˣ) : ℂ) ^ m * ⟪F.ι (κ Q), F.π (x, 1) (F.ι (κ P'))⟫_ℂ
  have h1 : ∀ P', D 1 P' = 0 := by
    intro P'
    simp only [D, map_one, Units.val_one, phiFr_one br hfr, hL.one _ (hL.mem P'), _root_.one_zpow, mul_one]
    rw [show ((1 : T₁.G), (1 : T₂.G)) = 1 from rfl, map_one, ContinuousLinearMap.one_apply, hip, sub_self]
  have hder : ∀ Y ∈ upq p q, ∀ x P', HasDerivAt (fun t : ℝ => D (x * T₁.expt (t • Y)) P') (D x (aY Y P')) 0 := by
    intro Y hY x P'
    have hYt : ∀ t : ℝ, t • Y ∈ upq p q := fun t => GlobalTheory.FockEmbExp.smul_mem hY t
    have hhU := hmemU x
    have hh'U := hmemU x⁻¹
    have hhh' : phiFr fr br e ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q) *
        phiFr fr br e ((T₁.cov x⁻¹ : GL (Ix p q) ℂ) : Mat p q) = 1 := by
      rw [← phiFr_mul br hfr, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, phiFr_one br hfr]
    have hEΘ : A (phiFr fr br e ((T₁.cov x⁻¹ : GL (Ix p q) ℂ) : Mat p q)) (pt Q) ∈ Θ := hL.stable _ hh'U _ (hL.mem Q)
    have hQ : A (phiFr fr br e ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q))
        (A (phiFr fr br e ((T₁.cov x⁻¹ : GL (Ix p q) ℂ) : Mat p q)) (pt Q)) = pt Q := by
      rw [← hL.mul _ hhU _ hh'U _ (hL.mem Q), hhh', hL.one _ (hL.mem Q)]
    have hXlie := phiFr_lie br hfr hG hs hY
    have hκ : κ (aY Y P') = fockAct1 p q r s Y (κ P') + ((c : ℂ) * Y.trace) • κ P' := by
      simp only [aY, LinearEquiv.apply_symm_apply]
    have hpol : GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.PolDer A pt (phiFr fr br e Y) P' (aY Y P') := (hS.der Y hY P' (aY Y P')).mpr hκ
    have hexpU : ∀ t : ℝ, NormedSpace.exp (t • phiFr fr br e Y) ∈ Formalism.QuantumDeterminants.UH G := by
      intro t
      rw [phiFr_exp br hfr Y t, ← T₁.expt_cov _ (hYt t)]
      exact hmemU _
    have hfun1 : ∀ t : ℝ, ip (A (phiFr fr br e ((T₁.cov (x * T₁.expt (t • Y)) : GL (Ix p q) ℂ) : Mat p q)) (pt P')) (pt Q)
        = ip (A (NormedSpace.exp (t • phiFr fr br e Y)) (pt P'))
            (A (phiFr fr br e ((T₁.cov x⁻¹ : GL (Ix p q) ℂ) : Mat p q)) (pt Q)) := by
      intro t
      rw [map_mul, Units.val_mul, T₁.expt_cov _ (hYt t), phiFr_mul br hfr, ← phiFr_exp br hfr Y t,
        hL.mul _ hhU _ (hexpU t) _ (hL.mem P')]
      conv_lhs => rw [← hQ]
      rw [hL.unit _ hhU _ (hL.stable _ (hexpU t) _ (hL.mem P')) _ hEΘ]
    have hfun2 : ∀ t : ℝ, (N : ℂ) * ((T₁.sq (x * T₁.expt (t • Y)) : ℂˣ) : ℂ) ^ m *
        ⟪F.ι (κ Q), F.π (x * T₁.expt (t • Y), 1) (F.ι (κ P'))⟫_ℂ
        = (N : ℂ) * ((T₁.sq x : ℂˣ) : ℂ) ^ m * (Complex.exp (↑t * ((c : ℂ) * Y.trace)) *
          ⟪F.ι (κ Q), F.π (x, 1) (F.π (T₁.expt (t • Y), 1) (F.ι (κ P')))⟫_ℂ) := by
      intro t
      rw [map_mul, Units.val_mul, GlobalTheory.CoverExp.sq_expt T₁ (hYt t), mul_zpow, ← Complex.exp_int_mul,
        show ((x * T₁.expt (t • Y), (1 : T₂.G))) = (x, 1) * (T₁.expt (t • Y), 1) by simp, map_mul,
        ContinuousLinearMap.mul_apply, Matrix.trace_smul, Complex.real_smul, hmC]
      ring_nf
    have hD : (fun t : ℝ => D (x * T₁.expt (t • Y)) P') = fun t : ℝ => ip (A (NormedSpace.exp (t • phiFr fr br e Y)) (pt P'))
        (A (phiFr fr br e ((T₁.cov x⁻¹ : GL (Ix p q) ℂ) : Mat p q)) (pt Q)) - (N : ℂ) * ((T₁.sq x : ℂˣ) : ℂ) ^ m *
          (Complex.exp (↑t * ((c : ℂ) * Y.trace)) *
            ⟪F.ι (κ Q), F.π (x, 1) (F.π (T₁.expt (t • Y), 1) (F.ι (κ P')))⟫_ℂ) := by
      funext t
      simp only [D]
      rw [hfun1 t, hfun2 t]
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp (↑t * ((c : ℂ) * Y.trace)))
        (Complex.exp (↑(0 : ℝ) * ((c : ℂ) * Y.trace)) * (1 * ((c : ℂ) * Y.trace))) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const ((c : ℂ) * Y.trace)).cexp
    have hin := (hasDerivAt_const (0 : ℝ) (F.ι (κ Q))).inner ℂ
      (((F.π (x, 1)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_fockData_expt_smul F hY (κ P') 0))
    have hd := (hL.der _ hXlie P' (aY Y P') hpol _ hEΘ).sub ((hexp.mul hin).const_mul ((N : ℂ) * ((T₁.sq x : ℂˣ) : ℂ) ^ m))
    rw [hD]
    refine hd.congr_deriv ?_
    rw [← hL.unit _ hhU _ (hL.mem _) _ hEΘ, hQ]
    simp only [D, hκ, map_add, map_smul, inner_add_right, inner_smul_right, inner_zero_left, Function.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', zero_smul, T₁.expt_zero, Prod.mk_one_one, map_one,
      ContinuousLinearMap.one_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, add_zero]
    ring
  have hb : ∀ Y ∈ upq p q, ∀ P', ∃ C r : ℝ, 0 < r ∧ ∀ k x, ‖D x ((aY Y)^[k] P')‖ ≤ C * (k.factorial : ℝ) / r ^ k := by
    intro Y hY P'
    have hiter : ∀ k, κ ((aY Y)^[k] P') =
        (fun w => fockAct1 p q r s Y w + ((c : ℂ) * Y.trace) • w)^[k] (κ P') := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        simp only [aY, LinearEquiv.apply_symm_apply]
    obtain ⟨C, ρ, hρ, hC⟩ : ∃ C ρ : ℝ, 0 < ρ ∧ ∀ k,
        ‖F.ι ((fun w => fockAct1 p q r s Y w + ((c : ℂ) * Y.trace) • w)^[k] (κ P'))‖ ≤ C * (k.factorial : ℝ) / ρ ^ k := by
      let f : ℕ → ℝ → F.H := fun k t => Complex.exp (↑t * ((c : ℂ) * Y.trace)) •
        F.π (T₁.expt (t • Y), 1) (F.ι ((fun w => fockAct1 p q r s Y w + ((c : ℂ) * Y.trace) • w)^[k] (κ P')))
      have hf : ∀ k t, HasDerivAt (f k) (f (k + 1) t) t := by
        intro k t
        have hexp : HasDerivAt (fun t : ℝ => Complex.exp (↑t * ((c : ℂ) * Y.trace)))
            (Complex.exp (↑t * ((c : ℂ) * Y.trace)) * (1 * ((c : ℂ) * Y.trace))) t :=
          ((hasDerivAt_id' t).ofReal_comp.mul_const ((c : ℂ) * Y.trace)).cexp
        have h := hexp.smul (hasDerivAt_fockData_expt_smul F hY
          ((fun w => fockAct1 p q r s Y w + ((c : ℂ) * Y.trace) • w)^[k] (κ P')) t)
        refine h.congr_deriv ?_
        simp only [f, Function.iterate_succ_apply', map_add, map_smul, smul_add, smul_smul, one_mul]
      have hA : AnalyticAt ℝ (f 0) 0 := by
        have h := (GlobalTheory.FockAlg.analyticOnNhd_orbit_pol p q r s T₀ T₁ T₂ F _ (GlobalTheory.FockEmbExp.left_mem hY r s)
          (κ P')).1 0 (Set.mem_univ _)
        have hfun : (fun t : ℝ => F.π (T₁.expt (t • Y), 1) (F.ι (κ P'))) = fun t : ℝ =>
            F.Om (T₀.expt (t • Matrix.reindex (lineEquiv p q r s) (lineEquiv p q r s)
              (Matrix.kroneckerMap (· * ·) Y (1 : Mat r s)))) (F.ι (κ P')) := by
          funext t
          rw [← GlobalTheory.FockEmbExp.emb_expt_left F hY t]
          rfl
        have hexpA : AnalyticAt ℝ (fun t : ℝ => Complex.exp (↑t * ((c : ℂ) * Y.trace))) 0 := by
          have h1 : AnalyticAt ℝ (fun t : ℝ => ((t : ℂ) * ((c : ℂ) * Y.trace))) 0 :=
            (Complex.ofRealCLM.analyticAt 0).mul analyticAt_const
          exact (analyticAt_cexp.restrictScalars).comp h1
        have h2 : AnalyticAt ℝ (fun t : ℝ => F.π (T₁.expt (t • Y), 1) (F.ι (κ P'))) 0 := by
          rw [hfun]
          exact h
        exact hexpA.smul h2
      obtain ⟨C, ρ, hρ, hb0⟩ := GlobalTheory.OrbitAnalytic.bound_of_analyticAt f hf 0 hA
      refine ⟨C, ρ, hρ, fun k => ?_⟩
      have h0 : f k 0 = F.ι ((fun w => fockAct1 p q r s Y w + ((c : ℂ) * Y.trace) • w)^[k] (κ P')) := by
        simp only [f, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, zero_smul, T₁.expt_zero,
          Prod.mk_one_one, map_one, ContinuousLinearMap.one_apply]
      rw [← h0]
      exact hb0 k
    have hsq : ∀ x : T₁.G, ‖((T₁.sq x : ℂˣ) : ℂ)‖ = 1 := by
      intro x
      have hdet : ‖(((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)).det‖ = 1 := by
        have h := congrArg Matrix.det (hUJ x)
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose] at h
        have hJ : (TH.Jm p q).det ≠ 0 := by
          unfold TH.Jm Formalism.UG.Jpq
          rw [Matrix.det_fromBlocks_zero₂₁]
          simp [Matrix.det_neg]
        have h2 : star (((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)).det * (((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)).det = 1 :=
          mul_right_cancel₀ hJ (by linear_combination h)
        rw [Complex.star_def, Complex.conj_mul'] at h2
        have h3 : ‖(((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)).det‖ ^ 2 = 1 := by exact_mod_cast h2
        have h4 := norm_nonneg (((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)).det
        nlinarith
      have h3 := congrArg (‖·‖) (T₁.sq_sq x)
      simp only [norm_pow, hdet] at h3
      have h4 := norm_nonneg ((T₁.sq x : ℂˣ) : ℂ)
      nlinarith
    have hre : ∀ P'' : MvPolynomial ι ℂ, (ip (pt P'') (pt P'')).re = N * ‖F.ι (κ P'')‖ ^ 2 := by
      intro P''
      rw [hip, Complex.re_ofReal_mul]
      congr 1
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (F.ι (κ P''))
    have hN := hF.1
    refine ⟨2 * N * ‖F.ι (κ Q)‖ * C, ρ, hρ, fun k x => ?_⟩
    have hι : ‖F.ι (κ ((aY Y)^[k] P'))‖ ≤ C * (k.factorial : ℝ) / ρ ^ k := by
      rw [hiter]
      exact hC k
    have t1 : ‖ip (A (phiFr fr br e ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)) (pt ((aY Y)^[k] P'))) (pt Q)‖ ≤
        N * ‖F.ι (κ ((aY Y)^[k] P'))‖ * ‖F.ι (κ Q)‖ := by
      have hcs := ip_sq_le hL (hL.stable _ (hmemU x) _ (hL.mem ((aY Y)^[k] P'))) (hL.mem Q)
      rw [hL.unit _ (hmemU x) _ (hL.mem _) _ (hL.mem _), hre, hre] at hcs
      have hnn : 0 ≤ N * ‖F.ι (κ ((aY Y)^[k] P'))‖ * ‖F.ι (κ Q)‖ :=
        mul_nonneg (mul_nonneg hN.le (norm_nonneg _)) (norm_nonneg _)
      nlinarith [norm_nonneg (ip (A (phiFr fr br e ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)) (pt ((aY Y)^[k] P'))) (pt Q))]
    have t2 : ‖(N : ℂ) * ((T₁.sq x : ℂˣ) : ℂ) ^ m * ⟪F.ι (κ Q), F.π (x, 1) (F.ι (κ ((aY Y)^[k] P')))⟫_ℂ‖ ≤
        N * (‖F.ι (κ Q)‖ * ‖F.ι (κ ((aY Y)^[k] P'))‖) := by
      rw [norm_mul, norm_mul, norm_zpow, hsq, _root_.one_zpow, mul_one, Complex.norm_real, Real.norm_of_nonneg hN.le]
      refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (le_of_eq ?_)) hN.le
      rw [show F.π (x, 1) = F.Om (F.emb (x, 1)) from rfl, F.isom]
    show ‖ip (A (phiFr fr br e ((T₁.cov x : GL (Ix p q) ℂ) : Mat p q)) (pt ((aY Y)^[k] P'))) (pt Q) -
        (N : ℂ) * ((T₁.sq x : ℂˣ) : ℂ) ^ m * ⟪F.ι (κ Q), F.π (x, 1) (F.ι (κ ((aY Y)^[k] P')))⟫_ℂ‖ ≤ _
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := add_le_add t1 t2
      _ = 2 * N * ‖F.ι (κ Q)‖ * ‖F.ι (κ ((aY Y)^[k] P'))‖ := by ring
      _ ≤ 2 * N * ‖F.ι (κ Q)‖ * (C * (k.factorial : ℝ) / ρ ^ k) :=
        mul_le_mul_of_nonneg_left hι (mul_nonneg (mul_nonneg (by norm_num) hN.le) (norm_nonneg _))
      _ = 2 * N * ‖F.ι (κ Q)‖ * C * (k.factorial : ℝ) / ρ ^ k := by ring
  have := family_eq_zero T₁ hgen D aY hder hb h1 g P
  exact sub_eq_zero.mp this
end GlobalTheory.ArchRec.FockCoef
