-- Prove2me | solution 1 for GlobalTheory.RawLiftTrans.transLaws_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:51.209087+00:00
-- url     : https://prove2.me/submissions/9ff046fa-aa01-4097-93c9-6362a8bb53eb

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelSubgroupRestrictedProductOfLawsStatement
import Definitions.hex_4f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffHeckePolyOfComplex
import Definitions.hex_91.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomain
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_ae.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermitiStatement
import Definitions.hex_7a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormIntegralStarMulSqLeMulStatement
import Definitions.hex_3a.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalDoubleCosetRepresentativesStatement
import Definitions.hex_f0.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalHeckeSumPreservesPrincipalLevelFormsStatement
import Definitions.hex_7b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetHeckeSumPreservesPrincipalFormsStatement
import Definitions.hex_5e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormIntegralStarMulSqLe
import Theorems.hex_67.hex_7a.Thm_GlobalTheory_RawLiftTrans_norm_integral_star_mul_sq_le
import Theorems.hex_d1.hex_0e.Thm_GlobalTheory_RawLiftTrans_exists_cosetRep_levG
import Theorems.hex_23.hex_cc.Thm_GlobalTheory_RawLiftTrans_heckeOn_mem_wall
import Theorems.hex_09.hex_47.Thm_GlobalTheory_RawLiftTrans_rinv
import Theorems.hex_98.hex_09.Thm_GlobalTheory_RawLiftTrans_linv
import Theorems.hex_4f.hex_ee.Thm_GlobalTheory_RawLiftTrans_cont
import Theorems.hex_80.hex_4c.Thm_GlobalTheory_RawLiftTrans_heckeOn_single_apply
import Theorems.hex_06.hex_a7.Thm_GlobalTheory_RawLiftTrans_heckeOn_apply
import Theorems.hex_3f.hex_d2.Thm_GlobalTheory_RawLiftTrans_hecke_one
import Theorems.hex_71.hex_fa.Thm_GlobalTheory_RawLiftTrans_shift
import Theorems.hex_da.hex_8b.Thm_GlobalTheory_RawLiftTrans_sq_int
import Theorems.hex_ac.hex_15.Thm_GlobalTheory_RawLiftTrans_sq_int_tr
import Theorems.hex_51.hex_52.Thm_GlobalTheory_RawLiftTrans_int_tr
import Theorems.hex_63.hex_f4.Thm_GlobalTheory_RawLiftTrans_exists_ip
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_87.hex_3a.Thm_Formalism_IndefR_Mult_ipM_spec
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_88.hex_bc.Thm_GlobalTheory_LocalHeckeLevel_heckeOn_mem_wall
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_ad.hex_58.Thm_GlobalTheory_norm_integral_star_mul_sq_le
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open GlobalTheory GlobalTheory.RawLiftTrans
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}
set_option maxHeartbeats 1600000
namespace GlobalTheory.RawLiftTrans
theorem _root_.solution {F : Face D A} (hL : Laws R F) (hLP : LevProd R i) : TransLaws R i := by
  classical
  have hHW := hL.models.HW i (sg0 D A)
  have hW : ∀ x, (R.HW i (sg0 D A)).e x ∈ R.Wall i (sg0 D A) := fun x => by
    rw [← hHW.2.1]; exact LinearMap.mem_range_self _ x
  have hfin : ∀ k ∈ levW R i, k ∈ GfC (Wc D i) := fun k hk => hLP.1 hk
  have ha : ∀ v f, IsFinIdem D v f → ∀ α, SuppF (Wc D i) f α → ∃ C : Finset (GA D (Wc D i)),
      (∀ γ ∈ C, SuppF (Wc D i) f γ) ∧ IsCosetRep (Wc D i) {k | k ∈ levW R i ∧ SuppF (Wc D i) f k} α C :=
    fun v f hf α hα => exists_cosetRep_levG _ _ _ v f hf α hα
  have h1 : ∀ x y, trPair R i 1 x y = ⟪x, y⟫_ℂ := fun x y => by
    unfold trPair; rw [hecke_one]; exact (hHW.2.2 x y).symm
  by_cases hv : ∃ v0 : (R.MW i (sg0 D A)).Vec,
      ∏ τ, ⟪((v0 τ : (R.MW i (sg0 D A)).sm τ) : (R.MW i (sg0 D A)).H τ), (v0 τ : (R.MW i (sg0 D A)).H τ)⟫_ℂ ≠ 0
  swap
  · push_neg at hv
    have hz : ∀ T : MMap (R.MW i (sg0 D A)), T = 0 := by
      intro T; ext v g
      obtain ⟨τ, -, hτ⟩ := Finset.prod_eq_zero_iff.1 (hv v)
      have : v τ = 0 := Subtype.ext (inner_self_eq_zero.1 hτ)
      simp [T.map_coord_zero τ this]
    have hx0 : ∀ x : (R.HW i (sg0 D A)).H, x = 0 := fun x =>
      hHW.1 (by rw [hz ((R.HW i (sg0 D A)).e x), map_zero])
    have ht0 : ∀ γ x y, trPair R i γ x y = 0 := by
      intro γ x y
      rw [hx0 x, hx0 y, ← inner_zero_left (𝕜 := ℂ) (0 : (R.HW i (sg0 D A)).H)]
      unfold trPair
      rw [map_zero, map_zero, hHW.2.2 0 0, map_zero]
    refine ⟨ha, fun v f hf α hα C hC hR y => ⟨0, by rw [hz ((R.HW i _).e 0), hz (heckeOn _ C _)], fun γ _ x => by
      simp [ht0]⟩, fun γ _ => ⟨0, by simp, fun x y => by simp [ht0]⟩, fun γ _ k _ k' _ x y => by simp [ht0],
      fun γ _ x y => by simp [ht0], h1⟩

  obtain ⟨v0, hv0⟩ := hv
  set P := ∏ τ, ⟪((v0 τ : (R.MW i (sg0 D A)).sm τ) : (R.MW i (sg0 D A)).H τ), (v0 τ : (R.MW i (sg0 D A)).H τ)⟫_ℂ
    with hP
  set cst : ℂ := ∏ ρ, ((dimK _ _ (kapAt (Wc D i) (sg0 D A) ρ) : ℚ) : ℂ) with hcst
  set e := (R.HW i (sg0 D A)).e with he
  have hI : ∀ x y γ, IntegrableOn (fun g => star (e x v0 g) * e y v0 (g * γ)) (R.fdW i) (R.νW i) :=
    fun x y γ => int_tr hL (hW x) (hW y) v0 v0 γ
  have htp : ∀ γ ∈ GfC (Wc D i), ∀ x y, trPair R i γ x y =
      cst * (∫ g in R.fdW i, star (e x v0 g) * e y v0 (g * γ) ∂(R.νW i)) / P := by
    intro γ hγ x y
    have h := ipM_spec _ _ _ _ _ (exists_ip hL hLP hγ (hW x) (hW y)) v0 v0
    simp only [heckeOn_single_apply] at h
    rw [eq_div_iff hv0]
    show cst * ipM _ _ _ _ _ * P = _
    rw [mul_assoc, ← h.2]
  have hb : ∀ v f, IsFinIdem D v f → ∀ α, SuppF (Wc D i) f α → ∀ C : Finset (GA D (Wc D i)),
      (∀ γ ∈ C, SuppF (Wc D i) f γ) → IsCosetRep (Wc D i) {k | k ∈ levW R i ∧ SuppF (Wc D i) f k} α C →
      ∀ y, ∃ y', e y' = heckeOn (R.MW i (sg0 D A)) C (e y) ∧
        ∀ γ ∈ GfC (Wc D i), ∀ x, trPair R i γ x y' = ∑ δ ∈ C, trPair R i (γ * δ) x y := by
    intro v f hf α hα C hC hR y
    obtain ⟨y', hy'⟩ : heckeOn (R.MW i (sg0 D A)) C (e y) ∈ LinearMap.range e := by
      rw [he, hHW.2.1]; exact heckeOn_mem_wall hLP v f hf α hα C hC hR _ (hW y)
    refine ⟨y', hy', fun γ hγ x => ?_⟩
    have hCf : ∀ δ ∈ C, δ ∈ GfC (Wc D i) := fun δ hδ => (hR.1 δ hδ).1
    rw [htp γ hγ, Finset.sum_congr rfl fun δ hδ => htp (γ * δ) (mul_mem hγ (hCf δ hδ)) x y, ← Finset.sum_div,
      ← Finset.mul_sum, ← integral_finset_sum _ fun δ _ => hI x y (γ * δ)]
    congr 3
    funext g
    rw [hy', heckeOn_apply, Finset.mul_sum]
    simp only [mul_assoc]
  have hd : ∀ γ ∈ GfC (Wc D i), ∀ k ∈ levW R i, ∀ k' ∈ levW R i, ∀ x y,
      trPair R i (k * γ * k') x y = trPair R i γ x y := by
    intro γ hγ k hk k' hk' x y
    rw [htp _ (mul_mem (mul_mem (hfin k hk) hγ) (hfin k' hk')), htp _ hγ]
    have e1 : ∀ g, e y v0 (g * (k * γ * k')) = e y v0 (g * k * γ) := fun g => by
      rw [show g * (k * γ * k') = g * k * γ * k' by group, rinv hLP (hW y) v0 hk']
    simp only [e1]
    have hs := shift hL (fun g => star (e x v0 (g * k⁻¹)) * e y v0 (g * γ))
      (fun δ hδ g => by simp only [mul_assoc, linv (hW x) v0 hδ, linv (hW y) v0 hδ]) k
    simp only [mul_inv_cancel_right, rinv hLP (hW x) v0 (inv_mem hk)] at hs
    rw [hs]
  have hcs : (starRingEnd ℂ) cst = cst := by rw [hcst, map_prod]; simp
  have hPs : (starRingEnd ℂ) P = P := by
    rw [hP, map_prod]; exact Finset.prod_congr rfl fun τ _ => inner_conj_symm _ _
  have hsym : ∀ γ ∈ GfC (Wc D i), ∀ x y, trPair R i γ⁻¹ x y = star (trPair R i γ y x) := by
    intro γ hγ x y
    rw [htp _ (inv_mem hγ), htp _ hγ, Complex.star_def, map_div₀, map_mul, hcs, hPs]
    congr 2
    have hs := shift hL (fun g => star (e x v0 g) * e y v0 (g * γ⁻¹))
      (fun δ hδ g => by simp only [mul_assoc, linv (hW x) v0 hδ, linv (hW y) v0 hδ]) γ
    simp only [mul_inv_cancel_right, Complex.star_def] at hs
    rw [← hs, ← integral_conj]
    congr 1; funext g
    simp only [map_mul, Complex.star_def, Complex.conj_conj]; ring
  refine ⟨ha, hb, ?_, hd, hsym, h1⟩

  intro γ hγ
  haveI : IsTopologicalGroup (GA D (Wc D i)) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  haveI : BorelSpace (GA D (Wc D i)) := ⟨rfl⟩
  have hn2 : ∀ z : (R.HW i (sg0 D A)).H, ‖⟪z, z⟫_ℂ‖ = ‖z‖ ^ 2 := fun z => by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have hsq : ∀ x, ‖x‖ ^ 2 = ‖cst‖ * ‖∫ g in R.fdW i, star (e x v0 g) * e x v0 g ∂(R.νW i)‖ / ‖P‖ := fun x => by
    rw [← hn2, ← h1, htp 1 (one_mem _), norm_div, norm_mul]; simp only [mul_one]
  have hab : ∀ x y, ‖∫ g in R.fdW i, star (e x v0 g) * e y v0 (g * γ) ∂(R.νW i)‖ ^ 2 ≤
      ‖∫ g in R.fdW i, star (e x v0 g) * e x v0 g ∂(R.νW i)‖ * ‖∫ g in R.fdW i, star (e y v0 g) * e y v0 g ∂(R.νW i)‖ := by
    intro x y
    have hcs' := norm_integral_star_mul_sq_le ((R.νW i).restrict (R.fdW i)) (e x v0) (fun g => e y v0 (g * γ))
      (cont (hW x) v0).aestronglyMeasurable ((cont (hW y) v0).comp (continuous_mul_right γ)).aestronglyMeasurable
      (sq_int hL (hW x) v0) (sq_int_tr hL (hW y) v0 γ)
    have hsh := shift hL (fun g => star (e y v0 g) * e y v0 g)
      (fun δ hδ g => by simp only [linv (hW y) v0 hδ]) γ
    rw [hsh] at hcs'
    refine hcs'.trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul (Complex.abs_re_le_norm _) (Complex.abs_re_le_norm _) (abs_nonneg _) (norm_nonneg _)
  have hbd : ∀ x y, ‖trPair R i γ x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    intro x y
    have key : (‖cst‖ * ‖∫ g in R.fdW i, star (e x v0 g) * e y v0 (g * γ) ∂(R.νW i)‖ / ‖P‖) ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := by
      rw [mul_pow, hsq x, hsq y, div_pow, mul_pow]
      rw [div_mul_div_comm, ← mul_pow, mul_mul_mul_comm, ← sq]
      gcongr
      all_goals first
        | positivity
        | exact (sq _).ge
        | (rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hab x y) (by positivity))
    rw [htp γ hγ, norm_div, norm_mul, one_mul]
    have h0 : 0 ≤ ‖cst‖ * ‖∫ g in R.fdW i, star (e x v0 g) * e y v0 (g * γ) ∂(R.νW i)‖ / ‖P‖ := by positivity
    nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]

  have hadd1 : ∀ x1 x2 y : (R.HW i (sg0 D A)).H, trPair R i γ (x1 + x2) y = trPair R i γ x1 y + trPair R i γ x2 y := by
    intro x1 x2 y
    have hf : ∀ g : GA D (Wc D i), star (e (x1 + x2) v0 g) * e y v0 (g * γ) =
        star (e x1 v0 g) * e y v0 (g * γ) + star (e x2 v0 g) * e y v0 (g * γ) := fun g => by
      simp only [map_add, MultilinearMap.add_apply, Pi.add_apply, Complex.star_def, add_mul]
    rw [htp γ hγ, htp γ hγ, htp γ hγ]
    simp only [hf]
    rw [integral_add (hI x1 y γ) (hI x2 y γ)]
    ring
  have hsm1 : ∀ (c : ℂ) (x y : (R.HW i (sg0 D A)).H), trPair R i γ (c • x) y = (starRingEnd ℂ) c • trPair R i γ x y := by
    intro c x y
    have hf : ∀ g : GA D (Wc D i), star (e (c • x) v0 g) * e y v0 (g * γ) = (starRingEnd ℂ) c * (star (e x v0 g) * e y v0 (g * γ)) :=
      fun g => by
        simp only [map_smul, MultilinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.star_def, map_mul]; ring
    rw [htp γ hγ, htp γ hγ]
    simp only [hf]
    rw [integral_const_mul (μ := (R.νW i).restrict (R.fdW i)) ((starRingEnd ℂ) c)
      (fun g => star (e x v0 g) * e y v0 (g * γ)), smul_eq_mul]
    ring
  have hadd2 : ∀ x y1 y2 : (R.HW i (sg0 D A)).H, trPair R i γ x (y1 + y2) = trPair R i γ x y1 + trPair R i γ x y2 := by
    intro x y1 y2
    have hf : ∀ g : GA D (Wc D i), star (e x v0 g) * e (y1 + y2) v0 (g * γ) =
        star (e x v0 g) * e y1 v0 (g * γ) + star (e x v0 g) * e y2 v0 (g * γ) := fun g => by
      simp only [map_add, MultilinearMap.add_apply, Pi.add_apply, mul_add]
    rw [htp γ hγ, htp γ hγ, htp γ hγ]
    simp only [hf]
    rw [integral_add (hI x y1 γ) (hI x y2 γ)]
    ring
  have hsm2 : ∀ (c : ℂ) (x y : (R.HW i (sg0 D A)).H), trPair R i γ x (c • y) = (RingHom.id ℂ) c • trPair R i γ x y := by
    intro c x y
    have hf : ∀ g : GA D (Wc D i), star (e x v0 g) * e (c • y) v0 (g * γ) = c * (star (e x v0 g) * e y v0 (g * γ)) := fun g => by
      simp only [map_smul, MultilinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [htp γ hγ, htp γ hγ]
    simp only [hf]
    rw [integral_const_mul (μ := (R.νW i).restrict (R.fdW i)) c
      (fun g => star (e x v0 g) * e y v0 (g * γ)), smul_eq_mul, RingHom.id_apply]
    ring
  let Bs : (R.HW i (sg0 D A)).H →ₗ⋆[ℂ] (R.HW i (sg0 D A)).H →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => trPair R i γ x y) hadd1 hsm1 hadd2 hsm2
  let Bc := Bs.mkContinuous₂ 1 hbd
  have hrep : ∀ x y, trPair R i γ x y = ⟪x, ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin Bc) y⟫_ℂ := fun x y => by
    rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]; rfl
  refine ⟨ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin Bc), ?_, hrep⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  have h2 := hbd (ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin Bc) y) y
  rw [hrep, hn2, one_mul] at h2
  nlinarith [norm_nonneg (ContinuousLinearMap.adjoint (InnerProductSpace.continuousLinearMapOfBilin Bc) y), norm_nonneg y]
end GlobalTheory.RawLiftTrans
