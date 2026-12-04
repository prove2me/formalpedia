-- Prove2me | solution 1 for GlobalTheory.ColApprox.exists_germ_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:25:00.961462+00:00
-- url     : https://prove2.me/submissions/3b9ab67b-014a-418e-a69f-9c681933bf49

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
import Theorems.hex_a4.hex_55.Thm_GlobalTheory_ColApprox_constantCoeff_substOnePointPowerSeries_eq_zero
import Theorems.hex_f4.hex_0f.Thm_GlobalTheory_ColApprox_constantCoeff_germEvalPair_eq_zero
import Theorems.hex_cb.hex_90.Thm_GlobalTheory_ColApprox_substTwoPointsPowerSeries_zero_of_vanish_first_axis
import Theorems.hex_b7.hex_cc.Thm_GlobalTheory_ColApprox_subst_germ
import Theorems.hex_1d.hex_ae.Thm_GlobalTheory_ColApprox_nc_exPt
import Theorems.hex_18.hex_ec.Thm_GlobalTheory_ColApprox_exPt_zero
import Theorems.hex_e8.hex_18.Thm_GlobalTheory_ColApprox_nc_lin
import Theorems.hex_12.hex_da.Thm_GlobalTheory_ColApprox_lin_zero
import Theorems.hex_40.hex_66.Thm_GlobalTheory_ColApprox_nc_pt
import Theorems.hex_81.hex_9f.Thm_GlobalTheory_ColApprox_nc_actPt
import Theorems.hex_3f.hex_46.Thm_GlobalTheory_ColApprox_nc_colSum
import Theorems.hex_c4.hex_02.Thm_GlobalTheory_ColApprox_int_map
import Theorems.hex_df.hex_46.Thm_GlobalTheory_ColApprox_int_colSum
import Theorems.hex_3e.hex_2e.Thm_GlobalTheory_ColApprox_hs_colExp
import Theorems.hex_60.hex_e9.Thm_GlobalTheory_ColApprox_subst_actPt
import Theorems.hex_7c.hex_6b.Thm_GlobalTheory_ColApprox_subst_colSum
import Theorems.hex_bb.hex_e2.Thm_GlobalTheory_ColApprox_subst_univ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_f4.hex_58.Thm_GlobalTheory_FGDepth_derivAt0_subst_linear_lipschitz
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b5.hex_d5.Thm_GlobalTheory_JetSer_IntTrans_expS_nsmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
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
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_74.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTb_mvIsInt_subst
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}
variable {Λ : Type} [Fintype Λ]
variable [CharZero C] {v : AddValuation C (WithTop ℝ)} {R : Type} [CommRing R] [Algebra R C] {O : Type} [CommRing O]
  [StarRing O] (B : FB R d O)
variable {G : FGLaw C d} (hGF : G.F = B.FK C) (hG : ∀ a, MvIsInt v (subst (twoVars C d) (G.F a)))
  {m : ℕ} (col : Λ → Fin m) (u : Λ → Fin d → C) (σ : Fin m → O → C)
  (heig : ∀ a l, (dAct C B a).mulVec (u l) = σ (col l) a • u l)
include hGF heig
namespace GlobalTheory.ColApprox
theorem _root_.solution (hR : ∀ r, IsIntV v (algebraMap R C r)) {h : PS C 2 d} (hc : B.IsCanonGauge C h) (w0 : O)
    (hu : ∀ l e, IsIntV v (u l e)) (hσ : ∀ b a, IsIntV v (σ b a)) {n : ℕ}
    (hU : ∀ x : Fin m → Fin n → O, ∃ U : PS R m d, FB.toK C U = FB.expS C ((∑ j : Fin n, ev (n := m)
      ![colSum B (fun b => x b j) (List.finRange m)] (B.hL C h w0)) - ∑ b : Fin m, ∑ b' : Fin m, ev (n := m)
        ![pt C d b, comp1 (B.actK C (w0 * ∑ j : Fin n, star (x b j) * x b' j)) (pt C d b')] h))
    (P : MvPolynomial Λ C) (k : ℕ) (g : PS C n d) (hg : MvIsInt v g) :
    ∃ K : ℝ, ∀ (M : ℝ) (x : Fin m → Fin n → O) (β : Fin m → Fin n → C), (∀ b j, IsIntV v (β b j)) →
      (∀ b j, ((M : ℝ) : WithTop ℝ) ≤ v (β b j - σ b (x b j))) →
      (∀ b b', ((M : ℝ) : WithTop ℝ) ≤ v (σ b' (w0 * ∑ j : Fin n, star (x b j) * x b' j))) →
      ∃ f : PS C m d, MvIsInt v f ∧ ((M - K : ℝ) : WithTop ℝ) ≤
        v (derivAt0 P (subst (fun q : Fin n × Fin d => exPt (logFGLOf v G hG) (lin u fun l => β (col l) q.1) q.2)
            (g * FB.expS C ((k : C) • ∑ j : Fin n, ev (n := n) ![pt C d j] (B.hL C h w0)))) -
          derivAt0 P (subst (colExp col u (logFGLOf v G hG)) f)) := by
  set L := logFGLOf v G hG with hL
  have ch : constantCoeff h = 0 := by
    have h0 := congrArg constantCoeff (substTwoPointsPowerSeries_zero_of_vanish_first_axis (τ := Fin 2 × Fin d) (a := 0) (fun _ => by simp) hc.ax1)
    have e : ev2 (0 : Fin d → PS C 2 d) 0 h = subst ((0 : Fin 2 × Fin d → C) • X) h := by
      unfold ev2; congr 1; funext ⟨j, i⟩; fin_cases j <;> simp
    rw [e, ← rescale_eq_subst, rescale_zero_apply] at h0
    simpa using h0
  have cL : constantCoeff (B.hL C h w0) = 0 := constantCoeff_germEvalPair_eq_zero (nc_pt 0) (nc_actPt B w0 0) ch
  obtain ⟨K, hK⟩ := GlobalTheory.FGDepth.derivAt0_subst_linear_lipschitz C v ((Fin n ⊕ Fin m ⊕ Fin m × Fin m) × Fin d) Λ P
    (germ (τ := (Fin n ⊕ Fin m ⊕ Fin m × Fin m) × Fin d) (B.hL C h w0) h k g
      (fun j => exPt L fun e => X (Sum.inl j, e)) (fun b => exPt L fun e => X (Sum.inr (Sum.inl b), e))
      fun b b' => exPt L fun e => X (Sum.inr (Sum.inr (b, b')), e))
  refine ⟨K, fun M x β hβ h1 h2 => ?_⟩
  obtain ⟨U, hU⟩ := hU x
  have hΦ : ∀ j, NC (colSum (C := C) B (fun b => x b j) (List.finRange m)) := fun j => nc_colSum B _ _
  have imul : ∀ a b : C, IsIntV v a → IsIntV v b → IsIntV v (a * b) := fun a b ha hb => by
    unfold IsIntV at *
    rw [v.map_mul]; exact add_nonneg ha hb
  have ico : ∀ (γ : Fin m → Fin n → C) (δ : Fin m → Fin m → C), (∀ b j, IsIntV v (γ b j)) →
      (∀ b j, IsIntV v (δ b j)) → ∀ s l, IsIntV v (coefs col γ δ s l) := by
    rintro γ δ hγ hδ (j | b | q) l
    · exact hγ _ _
    · simp only [coefs, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> simp [IsIntV]
    · simp only [coefs, Sum.elim_inr]; split_ifs
      · exact hδ _ _
      · simp [IsIntV]
  have key := hK M (fun s l => coefs col β 0 s.1 l * u l s.2)
    (fun s l => coefs col (fun b j => σ b (x b j))
      (fun b b' => σ b' (w0 * ∑ j : Fin n, star (x b j) * x b' j)) s.1 l * u l s.2)
    (fun s l => imul _ _ (ico _ _ hβ (fun _ _ => by simp [IsIntV]) _ _) (hu _ _))
    (fun s l => imul _ _ (ico _ _ (fun _ _ => hσ _ _) (fun _ _ => hσ _ _) _ _) (hu _ _)) (by
      rintro ⟨s, e⟩ l
      rw [← sub_mul, v.map_mul]
      refine le_add_of_le_of_nonneg ?_ (hu _ _)
      rcases s with j | b | q
      · exact h1 _ _
      · simp [coefs]
      · simp only [coefs, Sum.elim_inr]; split_ifs
        · simpa using h2 q.1 q.2
        · simp)
  rw [subst_univ u L cL ch, subst_univ u L cL ch] at key
  refine ⟨ev (fun j => colSum B (fun b => x b j) (List.finRange m)) g * FB.toK C U ^ k, ?_, ?_⟩
  · rw [← map_pow]
    intro α
    rw [coeff_mul]
    exact v.map_le_sum fun q _ => imul _ _ (ReciprocityTheory.ChartRestriction.G.Sh.PTb.mvIsInt_subst v hg
      (fun q => int_colSum B hR _ _ _) (fun q => hΦ q.1 q.2) _) (int_map hR _ _)
  convert key using 4
  · have hp : ∀ j, NC (exPt L (lin u fun l => β (col l) j)) := fun j => nc_exPt L (nc_lin _ _)
    have hs : HasSubst (fun q : Fin n × Fin d => exPt L (lin u fun l => β (col l) q.1) q.2) :=
      hasSubst_of_constantCoeff_zero fun q => hp q.1 q.2
    have e0 : g * FB.expS C ((k : C) • ∑ j : Fin n, ev (n := n) ![pt C d j] (B.hL C h w0)) =
        germ (m := 0) (B.hL C h w0) h k g (pt C d) (fun _ => 0) fun _ _ => 0 := by
      unfold germ
      rw [show (fun q : Fin n × Fin d => pt C d q.1 q.2) = X from rfl, subst_self]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      rfl
    rw [e0, subst_germ k g cL ch hs nc_pt (fun _ _ => by simp) fun _ _ _ => by simp]
    have e1 : ∀ b b' : Fin m, coefs col β 0 (Sum.inr (Sum.inr (b, b'))) = 0 := fun b b' => by
      funext l; simp [coefs]
    simp only [germ, pt, subst_X hs, e1, lin_zero, exPt_zero, substTwoPointsPowerSeries_zero_of_vanish_first_axis (nc_exPt L (nc_lin _ _)) hc.ax1,
      Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const_zero]
    rfl
  · have hs := hs_colExp col u L
    have e0 : ev (fun j => colSum B (fun b => x b j) (List.finRange m)) g * FB.toK C U ^ k =
        germ (B.hL C h w0) h k g (fun j => colSum B (fun b => x b j) (List.finRange m)) (pt C d)
          fun b b' => comp1 (B.actK C (w0 * ∑ j : Fin n, star (x b j) * x b' j)) (pt C d b') := by
      rw [hU, ← GlobalTheory.JetSer.IntTrans.expS_nsmul]
      · rfl
      · rw [map_sub, map_sum, map_sum, sub_eq_zero]
        refine (Finset.sum_eq_zero fun j _ => constantCoeff_substOnePointPowerSeries_eq_zero (hΦ j) cL).trans (Finset.sum_eq_zero fun b _ => ?_).symm
        rw [map_sum]
        exact Finset.sum_eq_zero fun b' _ => constantCoeff_germEvalPair_eq_zero (nc_pt b) (nc_actPt B _ b') ch
    rw [e0, subst_germ k g cL ch hs hΦ nc_pt fun b b' => nc_actPt B _ b']
    congr 1
    · funext j
      rw [subst_colSum B hGF hG col u σ heig]
      congr 2
      funext l
      rw [← Fin.sum_univ_def]
      simp [coefs]
    · funext b e
      exact subst_X hs _
    · funext b b'
      exact subst_actPt B hGF hG col u σ heig _ _
end GlobalTheory.ColApprox
