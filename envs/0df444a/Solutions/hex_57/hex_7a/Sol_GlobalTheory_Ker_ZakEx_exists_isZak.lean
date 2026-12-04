-- Prove2me | solution 1 for GlobalTheory.Ker.ZakEx.exists_isZak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:39:11.107141+00:00
-- url     : https://prove2.me/submissions/bacc8c0d-ff38-426f-87f9-7796b965a9f5

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussRMulFactor
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisGFixOfMemLattice
import Definitions.hex_5e.hex_16.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticCharacterRealFinitePointsMatchStatement
import Definitions.hex_de.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPointsClassicalModelRealVectorSpaceStatement
import Definitions.hex_14.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompactStatement
import Definitions.hex_df.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaFunctionSpaceHeisenbergLawsStatement
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicZakThetaExistsUnique
import Theorems.hex_85.hex_ce.Thm_GlobalTheory_Ker_ZakEx_exists_extension
import Theorems.hex_73.hex_02.Thm_GlobalTheory_Ker_ZakEx_row_mem
import Theorems.hex_b6.hex_0c.Thm_GlobalTheory_Ker_ZakEx_stdL_full
import Theorems.hex_75.hex_f9.Thm_GlobalTheory_Ker_ZakEx_psi_hat
import Theorems.hex_19.hex_31.Thm_GlobalTheory_Ker_ZakEx_fin_sub
import Theorems.hex_eb.hex_b0.Thm_GlobalTheory_Ker_ZakEx_nsmul_cancel
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_71.hex_c1.Thm_GlobalTheory_Ker_HatLat_fin_sub
import Theorems.hex_d6.hex_bd.Thm_GlobalTheory_Ker_heisG_fix_of_mem_lattice
import Theorems.hex_d8.hex_9b.Thm_GlobalTheory_Ker_thR_laws
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right
import Theorems.hex_6f.hex_93.Thm_GlobalTheory_OrientedHeis_symplOH_fin_real
import Theorems.hex_28.hex_1a.Thm_GlobalTheory_SW_HaarLevel_nsmul_cancel
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_90.hex_dc.Thm_GlobalTheory_T_completedTensorLattice_strongApprox_open_compact
import Theorems.hex_ff.hex_05.Thm_GlobalTheory_T_realPoints_classicalModel_realVectorSpace
import Theorems.hex_03.hex_d2.Thm_GlobalTheory_T_symplecticCharacter_real_finite_points_match
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_7e.hex_74.Thm_GlobalTheory_ThetaSpace_stdL_full
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_WeilVacMove_symplOH_add_right
import Theorems.hex_15.hex_61.Thm_GlobalTheory_WeilVacMove_symplOH_fin_real
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_WeilVacMove_symplOH_skew
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_5a.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimA_sympl
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.ZakEx
open GlobalTheory.WeilVacMove
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.Ker.ZakEx
theorem _root_.solution (C : Ctx S T) {x : Frame C.X.Ψ T.rank} (hx : x ∈ C.X.dom) {φ : TF S.rank C.g}
    (hφ : SW.IsSB φ) : ∃ f, C.IsZak x φ f := by
  obtain ⟨N, hN, hfix⟩ := heisG_fix_of_mem_lattice _ _ C.X C.g C.q0 C.hr C.bas C.idx S.rank C.sympl C.even φ hφ
  obtain ⟨hsm, hth, -⟩ := thR_laws _ _ C.X C.g C.q0 C.hr C.bas C.idx S.rank C.sympl C.even x hx φ hφ
  obtain ⟨h1, h2, h3, -, h5, -⟩ := GlobalTheory.T.completedTensorLattice_strongApprox_open_compact D S T C _ C.X.Λ (stdL_full _ _) ⟨C.X.Λ_fg, C.X.Λ_span⟩
  obtain ⟨-, s2, -, -, -, -, -, s8⟩ := GlobalTheory.T.symplecticCharacter_real_finite_points_match D S T C
  obtain ⟨R, -, r1, r2, r3, r4, r5, r6, -⟩ := GlobalTheory.T.realPoints_classicalModel_realVectorSpace D S T C
  set H := hatA S T (tens (GlobalTheory.SW.stdL D.host.E S.rank) C.X.Λ) with hH
  let p : WO S T →+ WR C.X S.rank := AddMonoidHom.mk' C.realPt r2
  let q : Matrix (Fin S.rank) (Fin T.rank) D.host.E →+ WO S T :=
    AddMonoidHom.mk' (finW S T) fun y y' => (s8 y).2.2.2 y'
  have hfin : ∀ u ∈ H, IsFinPt ((2 * N) • u) := fun u hu => (h3 _ (H.nsmul_mem hu _)).1
  have hz : ∀ w : WO S T, IsRealPt w → IsFinPt w → w = 0 := fun w h h' => by rw [← r4 w h, r6 w h', map_zero]
  have hB : ∀ w ∈ thick H (2 * N), ∀ w' ∈ thick H (2 * N),
      C.ψ (symplOH S T w w') = cexp (π * I * (EFR C.X (C.realPt w) (C.realPt w') : ℝ)) := by
    rintro w ⟨u, hu, h⟩ w' ⟨u', hu', h'⟩
    have e : ∀ (w u : WO S T), u ∈ H → C.realPt w = C.realPt (w - (2 * N) • u) := fun w u hu => by
      have := r2 (w - (2 * N) • u) ((2 * N) • u)
      rwa [sub_add_cancel, r6 _ (hfin u hu), add_zero] at this
    have e2 := psi_hat C (H.nsmul_mem hu N) (H.nsmul_mem hu' (2 * N))
    rw [← mul_nsmul'] at e2
    rw [e w u hu, e w' u' hu', ← s2 _ _ h h']
    conv_lhs => rw [← sub_add_cancel w ((2 * N) • u), ← sub_add_cancel w' ((2 * N) • u')]
    rw [symplOH_add_left, symplOH_add_right, symplOH_add_right, (symplOH_fin_real S T _ _ (hfin u hu) h').1,
      (symplOH_fin_real S T _ _ (hfin u' hu') h).2, add_zero, zero_add, AddChar.map_add_eq_mul, e2, mul_one]
  refine exists_extension C.std p r1 (thR C.X C.bas C.idx φ x) hsm (thick H (2 * N)) (h5 _ (by omega))
    (fun w hw => ⟨0, H.zero_mem, by rwa [nsmul_zero, sub_zero]⟩) (fun w => ?_) ?_ (fun u hu hu' => ?_)
  · obtain ⟨y, hy⟩ := h1 _ (r5 w)
    obtain ⟨y', -, u, hu, e⟩ := (h3 _ hy).2 (2 * N) (by omega)
    refine ⟨ratW T S (y + y')ᵀ, ⟨_, rfl⟩, u, hu, ?_⟩
    have : w - ratW T S (y + y')ᵀ - (2 * N) • u =
        R (C.realPt w) + -(ratW T S (y + y')ᵀ - finW S T (y + y')) := by
      rw [eq_sub_of_add_eq' e.symm, (s8 y).2.2.2]
      abel
    rw [this]
    exact real_add (r3 _).1 (real_neg (s8 _).2.2.1)
  · rintro _ ⟨γ, rfl⟩ hγ w hw
    obtain ⟨y, rfl⟩ : ∃ y : Matrix (Fin S.rank) (Fin T.rank) D.host.E, yᵀ = γ := ⟨γᵀ, rfl⟩
    change ratW T S yᵀ ∈ thick H (2 * N) at hγ
    change thR C.X C.bas C.idx φ x (C.realPt (w + ratW T S yᵀ)) =
      C.ψ (-symplOH S T (ratW T S yᵀ) w) * thR C.X C.bas C.idx φ x (C.realPt w)
    have hfx : heisG C.X C.bas y φ = φ := by
      obtain ⟨u, hu, h⟩ := hγ
      have e := hz (finW S T y - (2 * N) • u) (by
        have := real_add h (real_neg (s8 y).2.2.1)
        rwa [neg_sub, add_comm, sub_add_sub_cancel] at this) (fin_sub (s8 y).2.1 (hfin u hu))
      have hN' : ((2 * N : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      obtain ⟨y₀, rfl⟩ : ∃ y₀ : Matrix (Fin S.rank) (Fin T.rank) D.host.E, ((2 * N : ℕ) : D.host.E) • y₀ = y :=
        ⟨_, smul_inv_smul₀ hN' y⟩
      have e' : finW S T (((2 * N : ℕ) : D.host.E) • y₀) = (2 * N) • finW S T y₀ := by
        rw [Nat.cast_smul_eq_nsmul]
        exact map_nsmul q _ _
      rw [sub_eq_zero, e'] at e
      have := nsmul_cancel (by omega) e
      exact hfix y₀ (row_mem ((h2 y₀).1 (this ▸ hu))) 2
    have := hth y (C.realPt w)
    rw [hfx] at this
    rw [← symplOH_skew, hB _ hw _ hγ, r2, (s8 y).1, this, ← mul_assoc, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, one_mul]
  · refine ⟨r6 u hu', fun w hw => ?_⟩
    rw [hB _ hw _ hu, r6 u hu']
    simp [EFR, hermC]
end GlobalTheory.Ker.ZakEx
