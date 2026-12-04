-- Prove2me | solution 1 for GlobalTheory.chartFrameTransport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:43.358275+00:00
-- url     : https://prove2.me/submissions/20ba39e1-ff0a-43aa-90ff-363eb36045cf

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_15.hex_99.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffEv
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_af.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralFramedPointDiagonalBiextensionIsoCompatiStatement
import Definitions.hex_bc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AdjointSeriesFramesPullbackStatement
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameAdjointnessSeriesOfPullbackStatement
import Definitions.hex_31.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsFrameGCoefficientRingBaseChangeStatement
import Definitions.hex_91.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFramesCoefficientRingBaseChangeStatement
import Definitions.hex_f8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetPointsUnitLawActionBaseChangeStatement
import Definitions.hex_1c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginBaseChangeStatement
import Definitions.hex_60.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CubeFramesMoveToPullbackTripleStatement
import Definitions.hex_bc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsCubeFramesFromPullbackTripleStatement
import Definitions.hex_3b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsAbelianSchemePullbackUniversalTripleStatement
import Definitions.hex_2a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetPointsUnitLawActionIffPullbackStatement
import Definitions.hex_df.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameFirstPartialLawIffPullbackStatement
import Definitions.hex_c7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSecondPartialLawIffPullbackStatement
import Definitions.hex_35.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidificationAtOriginIffPullbackStatement
import Definitions.hex_ec.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RigidifiedIsoMapsCubicalGeneratorStatement
import Definitions.hex_75.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullbackStatement
import Definitions.hex_33.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IntegralFramesTransportToFramedPoint
import Theorems.hex_93.hex_f5.Thm_GlobalTheory_FrameMove_corr_trans
import Theorems.hex_b1.hex_da.Thm_GlobalTheory_FrameMove_ad_const
import Theorems.hex_a6.hex_e9.Thm_GlobalTheory_FrameMove_isFrame_pull_iff
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_95.hex_7d.Thm_Formalism_L2_Pj_isFrame_iff
import Theorems.hex_3e.hex_ed.Thm_Formalism_L2_Pj_isPrim_iff
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_8b.hex_51.Thm_GlobalTheory_T_cubeFrames_move_to_pullback_triple
import Theorems.hex_6b.hex_9c.Thm_GlobalTheory_T_exists_cubeFrames_from_pullback_triple
import Theorems.hex_28.hex_8b.Thm_GlobalTheory_T_exists_frames_coefficientRing_baseChange
import Theorems.hex_b0.hex_91.Thm_GlobalTheory_T_integralFramedPoint_diagonalBiextensionIso_compatible
import Theorems.hex_b6.hex_ec.Thm_GlobalTheory_T_isAbelianScheme_pullback_universalTriple
import Theorems.hex_c8.hex_91.Thm_GlobalTheory_T_isFrameG_coefficientRing_baseChange
import Theorems.hex_a1.hex_30.Thm_GlobalTheory_T_jetPoints_unit_law_action_baseChange
import Theorems.hex_7b.hex_cd.Thm_GlobalTheory_T_jetPoints_unit_law_action_iff_pullback
import Theorems.hex_e8.hex_00.Thm_GlobalTheory_T_rigidificationAtOrigin_baseChange_alt
import Theorems.hex_79.hex_a5.Thm_GlobalTheory_T_rigidificationAtOrigin_iff_pullback
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_8b.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_DVR_corr_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
open GlobalTheory.FrameMove
set_option maxHeartbeats 1000000
namespace GlobalTheory
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H)
    (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], ChartFrameTrSt Xo c := by
  intro E _ _ _ H Dw l Xo c _ _ T io y I d B B' tgT xT eT wPT hF hA h1 h2 hs had hch hfr hpr _ hrig
  letI := io.toAlgebra
  intro x x' hx2 hx1
  obtain ⟨wP, hwP, wP', hwP', tw2, tw1⟩ := GlobalTheory.T.integralFramedPoint_diagonalBiextensionIso_compatible E H Dw l Xo c T io y I wPT hpr
  have hab : IsAbelianScheme I.t'.G := GlobalTheory.T.isAbelianScheme_pullback_universalTriple E H Dw l Xo _ I.t' _ I.m1
  let ψ : T.V →+* T.Fr := algebraMap T.V T.Fr
  have hb : spMap ψ = spMap ψ ≫ 𝟙 (Sp T.V) := (Category.comp_id _).symm
  obtain ⟨x'', hx''⟩ : ∃ x'' : ∀ m, jOG (spMap ψ) d m 1 ⟶ I.G.G, ∀ m, (x' m).left ≫ I.m2.φ = (x'' m).left :=
    ⟨fun m => Over.homMk ((x' m).left ≫ I.m2.φ) (by
      have h := Over.w (x' m)
      rw [Category.assoc, I.m2.cart.1.w, ← Category.assoc, h]
      simp [ψ]), fun m => rfl⟩
  have hx3 : ∀ m, (x'' m).left = spMap (jetCoef ψ (Fin 1 × Fin d) m) ≫ (xT m).left :=
    fun m => (hx'' m).symm.trans (hx2 m)
  have eF : B'.G.F = fun i => MvPowerSeries.map ψ (B.G.F i) := funext hF
  have eA : B'.A.act = fun a i => MvPowerSeries.map ψ (B.A.act a i) := funext fun a => funext (hA a)
  have ead : B'.ad = fun a => MvPowerSeries.map ψ (B.ad a) := funext had

  obtain ⟨e'', he'', hc''⟩ := GlobalTheory.T.exists_frames_coefficientRing_baseChange E H _ I.G T.V T.Fr ψ _ _ hb d xT x'' hx3 eT hfr.gen
  have fr'' : IsFrameG I.G (spMap ψ) d x'' B'.G.F B'.A.act B'.ph1 B'.ph2 B'.sy B'.ad e'' := by
    rw [eF, eA, ead, h1, h2, hs]
    exact GlobalTheory.T.isFrameG_coefficientRing_baseChange E H _ I.G T.V T.Fr ψ _ _ hb d xT x'' hx3 eT e'' hfr.gen he'' hc'' _ _ _ _ _ _ hfr
  have rig'' : Rig0G I.G (spMap ψ) d x'' B'.A.act e'' wPT := by
    rw [eA]
    exact GlobalTheory.T.rigidificationAtOrigin_baseChange_alt E H _ I.G T.V T.Fr ψ _ _ hb d xT x'' hx3 eT e'' hfr.gen he'' hc'' _ wPT hpr.1 hrig
  obtain ⟨z'', l'', a''⟩ := GlobalTheory.T.jetPoints_unit_law_action_baseChange E H _ I.G T.V T.Fr ψ _ _ hb d xT x'' hx3

  obtain ⟨z', l', a'⟩ := GlobalTheory.T.jetPoints_unit_law_action_iff_pullback E H _ I.G T.Fr _ I.t' I.m2 I.w2 I.rig2 d x'' x' hx''
  have h0 := z'.1 (z'' hch.zero) 0
  have hl := (l' B'.G.F).1 (by rw [eF]; exact l'' _ B.G.const hch.law)
  have ha := (a' B'.A.act).1 (by rw [eA]; exact a'' _ B.A.const hch.act)
  obtain ⟨e', he', tie2⟩ := GlobalTheory.T.cubeFrames_move_to_pullback_triple E H _ I.G T.Fr _ I.t' I.m2 I.w2 I.rig2 d x'' x' hx'' e'' he''
  have fr' := (isFrame_pull_iff I.G _ I.t' I.m2 I.w2 I.rig2 hab d x'' x' hx'' e'' e' he'' he' tie2 _ _ _ _ _ _
    B'.G.const B'.A.const (ad_const B') h0 hl ha).1 fr''
  have rig' := (GlobalTheory.T.rigidificationAtOrigin_iff_pullback E H _ I.G T.Fr _ I.t' I.m2 I.w2 I.rig2 d x'' x' hx'' e'' e' he'' he' tie2 wPT wP' hpr.1
    hwP' tw2 _ h0 B'.A.const).1 rig''

  obtain ⟨e, he, tie1⟩ := GlobalTheory.T.exists_cubeFrames_from_pullback_triple E H _ Xo.univ.t T.Fr _ I.t' I.m1 I.w1 I.rig1 d x x' hx1 e' he'
  have fr := (isFrame_pull_iff Xo.univ.t _ I.t' I.m1 I.w1 I.rig1 hab d x x' hx1 e e' he he' tie1 _ _ _ _ _ _
    B'.G.const B'.A.const (ad_const B') h0 hl ha).2 fr'
  have rig := (GlobalTheory.T.rigidificationAtOrigin_iff_pullback E H _ Xo.univ.t T.Fr _ I.t' I.m1 I.w1 I.rig1 d x x' hx1 e e' he he' tie1 wP wP'
    ((isPrim_iff wP).1 hwP).1 hwP' tw1 _ h0 B'.A.const).2 rig'
  refine ⟨e, wP, (isFrame_iff y.1 d x _ _ _ _ _ _ e).2 fr, hwP, rig, ⟨e', fun m => ⟨he' m, ?_, tie1 m⟩⟩,
    wP', hwP', tw2, tw1⟩
  obtain ⟨c₂, k₁, k₂⟩ := tie2 m
  exact ⟨c₂, corr_trans I.G.PP.isLB k₁ (hc'' m), k₂⟩
end GlobalTheory
