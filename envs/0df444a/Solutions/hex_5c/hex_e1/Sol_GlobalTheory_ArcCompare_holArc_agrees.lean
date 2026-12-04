-- Prove2me | solution 1 for GlobalTheory.ArcCompare.holArc_agrees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:28:43.854038+00:00
-- url     : https://prove2.me/submissions/ab250f7a-dfcc-4a74-a9f9-ae059f11f662

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicArcAgreesAnalyticDictionary
import Theorems.hex_af.hex_d6.Thm_GlobalTheory_ArcCompare_exists_linear
import Theorems.hex_dd.hex_5c.Thm_P2M_GlobalTheory_ArcCompare_eq_of_ex__smul_08b14ebd5720
import Theorems.hex_54.hex_88.Thm_GlobalTheory_ArcCompare_la_ext
import Theorems.hex_4e.hex_67.Thm_GlobalTheory_ArcCompare_im_eq_EF
import Theorems.hex_83.hex_28.Thm_GlobalTheory_ArcCompare_im_hermForm_eq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_26.hex_75.Thm_GlobalTheory_AnArc_EF_l_l
import Theorems.hex_0d.hex_dc.Thm_GlobalTheory_AnArc_EF_n_left
import Theorems.hex_91.hex_d8.Thm_GlobalTheory_AnArc_Pw_lattice
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_AnArc_Pw_smul
import Theorems.hex_8f.hex_67.Thm_GlobalTheory_AnArc_exists_BwMat_posDef
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d3.hex_00.Thm_GlobalTheory_ArcQ_holArc_nilpotent
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_96.hex_5c.Thm_GlobalTheory_FibreUnif_surjective_of_countable
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_c0.hex_fa.Thm_GlobalTheory_GtDict_IsFamFn_unique
import Theorems.hex_25.hex_fe.Thm_GlobalTheory_GtDict_hol_b
import Theorems.hex_a1.hex_be.Thm_GlobalTheory_GtDict_hol_chi
import Theorems.hex_5c.hex_9c.Thm_GlobalTheory_GtDict_shift
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_88.hex_62.Thm_GlobalTheory_ThetaOfArc_Same_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_cd.hex_c6.Thm_GlobalTheory_TorusExt_gtAct_unique
import Theorems.hex_c9.hex_d7.Thm_GlobalTheory_TorusExt_isIota_unique
import Theorems.hex_d0.hex_07.Thm_GlobalTheory_TorusExt_isTorusPtF_iff_isTorusPt
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_df.hex_fb.Thm_GlobalTheory_eq_zero_of_forall_smul_mem_countable
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_8e.hex_83.Thm_GlobalTheory_ringOfIntegers_coe_star
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_b8.hex_66.Thm_P2M_GlobalTheory_GtAn__ker_y_07eb55ab87c9
import Theorems.hex_13.hex_0c.Thm_P2M_GlobalTheory_GtAn__shift_be_44cc5ee77d7f
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_71.hex_d3.Thm_P2M_GlobalTheory_GtAn__y_onto_ddf1562eaa58
import Theorems.hex_ef.hex_df.Thm_P2M_GlobalTheory_GtDict_ex__b_left_00b18c753a3f
import Theorems.hex_d7.hex_87.Thm_P2M_GlobalTheory_GtDict_ex__eq_iff_40bae620818f
import Theorems.hex_52.hex_24.Thm_P2M_GlobalTheory_GtDict_isTorusPt_ex__b23f99267698
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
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
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_prodLpLattice
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.ringOfIntegers_coe_star
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcCompare
set_option maxHeartbeats 800000
namespace GlobalTheory.ArcCompare
theorem _root_.solution : Known → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (σ : c.F →+* ℂ) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (Ha : HolArc Y σ a χ W Fu) (Λ : GtAn₀ a), letI := H.starRing; ∃ (gam : (Fu.Di Ha.i).La ≃ₗ[𝓞 E] Λ.A.La) (h : (Fin g → ℂ) ≃ₗ[ℂ] Λ.A.V), (∀ z, Λ.ex₀ (h z) = Ha.ex₀ z) ∧ (∀ v, Λ.y (gam v) = Ha.y v) ∧ (∀ w v, h (Ha.Pw w v) = Λ.A.Pw w (gam v)) ∧ ∀ v v', Λ.A.EF (gam v) (gam v') = (Fu.Di Ha.i).EF v v' := by
  intro hK E _ _ _ H Dw l Xo c _ _ σ O _ β Y a χ W g ty Fu Ha Λ
  letI := H.starRing
  letI := TorusExt.gtGroup a.D₀ ℂ
  have hO : Countable (𝓞 E) := Finsupp.Countable.of_moduleFinite (R := ℤ)
  have hfin := (Fu.Di Ha.i).fin
  have cL : Countable (Fu.Di Ha.i).La := Finsupp.Countable.of_moduleFinite (R := 𝓞 E)
  have cA : Countable Λ.A.La := Finsupp.Countable.of_moduleFinite (R := ℤ)
  obtain ⟨nn, hN, -, -, hnn, -, hξ⟩ := holArc_nilpotent E H Dw l Xo c σ O β Y a χ W g ty Fu Ha
  have hP : ∀ w v, Ha.y v = 0 → Ha.Pw w v = Ha.P₀ v := fun w v hv => by
    rw [Ha.Pw_eq, hN, hnn v hv, map_zero, smul_zero, add_zero]
  obtain ⟨h₀, hh₀⟩ := exists_linear Λ.toGtDict hK.theta Ha.ex₀ Ha.add Ha.hol_b Ha.hol_chi
  have hinj : Function.Injective h₀ := (injective_iff_map_eq_zero h₀).2 fun z hz =>
    eq_zero_of_forall_smul_mem_countable (Set.countable_range Ha.P₀) fun s => by
      obtain ⟨v, -, e⟩ := (Ha.ker (s • z)).1 (by
        rw [← hh₀, map_smul, hz, smul_zero]; exact Λ.toGtDict.isZero_ex₀_zero)
      exact ⟨v, e.symm⟩
  have hsurj : Function.Surjective h₀ :=
    FibreUnif.surjective_of_countable h₀ (Set.countable_range Λ.A.P0) fun v => by
      obtain ⟨z, hz⟩ := Ha.onto (Λ.ex₀ v)
      obtain ⟨la, -, e⟩ := (Λ.toGtDict.ex₀_eq_iff v (h₀ z)).1 (by rw [hh₀, hz])
      exact ⟨z, la, e.symm⟩
  let h := LinearEquiv.ofBijective h₀ ⟨hinj, hsurj⟩
  have hh : ∀ z, Λ.ex₀ (h z) = Ha.ex₀ z := hh₀
  clear_value h
  clear hh₀ hinj hsurj h₀
  have hext : ∀ m m', Λ.y m = Λ.y m' → Λ.A.P0 m = Λ.A.P0 m' → m = m' := fun m m' hy =>
    la_ext Λ.A (Λ.eX.injective hy)
  have hg : ∀ v, ∃ m, Λ.y m = Ha.y v ∧ Λ.A.P0 m = h (Ha.P₀ v) := fun v => by
    obtain ⟨m, hm⟩ := Λ.y_onto (Ha.y v)
    obtain ⟨n, hn, e⟩ := (Λ.toGtDict.ex₀_eq_iff (h (Ha.P₀ v)) (Λ.A.P0 m)).1
      ((hh _).trans (TorusExt.isIota_unique (Ha.iota v) (hm ▸ Λ.iota m)))
    exact ⟨n + m, by simpa [hn] using hm, by rw [map_add, ← e, sub_add_cancel]⟩
  choose gm hgy hgP using hg
  have hgN : ∀ v, Λ.A.N (gm v) = h (Ha.N v) := fun v => eq_of_ex₀_smul Λ.toGtDict fun s => by
    rw [← map_smul h, hh]
    exact TorusExt.IsTorusPtF.unique ((TorusExt.isTorusPtF_iff_isTorusPt _ _).2 (Λ.shift_be s (gm v)))
      ((TorusExt.isTorusPtF_iff_isTorusPt _ _).2 (hgy v ▸ Ha.shift s v))
  have hgw : ∀ w v, h (Ha.Pw w v) = Λ.A.Pw w (gm v) := fun w v => by
    rw [Ha.Pw_eq, map_add, map_smul, AnArc.Pw_apply, hgP, hgN]
  obtain ⟨T₀, hT₀⟩ := Λ.A.exists_BwMat_posDef
  obtain ⟨w, hw, hw'⟩ : ∃ w : ℂ, Ha.T < w.im ∧ T₀ < w.im :=
    ⟨(max Ha.T T₀ + 1 : ℝ) * Complex.I, by simpa using (le_max_left _ _).trans_lt (lt_add_one _),
      by simpa using (le_max_right _ _).trans_lt (lt_add_one _)⟩
  obtain ⟨pl, pinj, -, -, Hm, hH, -, hE⟩ := Ha.period w hw
  obtain ⟨qinj, -, qspan⟩ := Λ.A.Pw_lattice (hT₀ w hw')
  have hlin : ∀ (x : 𝓞 E) z, h (fun k => ty k (x : E) * z k) = Λ.A.actV x (h z) := fun x z =>
    eq_of_ex₀_smul Λ.toGtDict fun s => by
      have e : s • (fun k => ty k (x : E) * z k) = fun k => ty k (x : E) * (s • z) k :=
        funext fun k => mul_left_comm _ _ _
      rw [← map_smul, ← map_smul, ← map_smul, hh, e]
      exact TorusExt.gtAct_unique hK.laws.globalFns (Ha.lin x (s • z)) (hh (s • z) ▸ Λ.lin x (h (s • z)))
  let gm₁ : (Fu.Di Ha.i).La →ₗ[𝓞 E] Λ.A.La :=
    { toFun := gm
      map_add' := fun v v' => qinj (by rw [map_add, ← hgw, ← hgw, ← hgw, map_add, map_add])
      map_smul' := fun x v => qinj (by
        rw [RingHom.id_apply, AnArc.Pw_smul, ← hgw, ← hgw, ← hlin]
        exact congrArg h (funext (pl x v))) }
  have ginj : Function.Injective gm₁ := fun v v' e =>
    pinj (h.injective ((hgw w v).trans ((congrArg _ e).trans (hgw w v').symm)))
  have gsurj : Function.Surjective gm₁ := fun m => by
    obtain ⟨v, hv⟩ := Ha.y_onto (Λ.y m)
    obtain ⟨n, hn, e⟩ := (Ha.ker (h.symm (Λ.A.P0 (m - gm v)))).1 (by
      rw [← hh, h.apply_symm_apply]
      exact (Λ.ker_y _).2 ⟨_, by rw [map_sub, hgy, hv, sub_self], rfl⟩)
    refine ⟨n + v, hext _ _ ((hgy _).trans (by rw [map_add, hn, zero_add, hv])) ((hgP _).trans ?_)⟩
    rw [map_add, map_add, ← e, h.apply_symm_apply, ← hgP, map_sub, sub_add_cancel]
  refine ⟨LinearEquiv.ofBijective gm₁ ⟨ginj, gsurj⟩, h, hh, hgy, hgw, ?_⟩
  have hD : ∀ v v', (hermForm Hm (h.symm (Λ.A.Pw w (gm v))) (h.symm (Λ.A.Pw w (gm v')))).im =
      (Fu.Di Ha.i).EF v v' := fun v v' => by
    rw [← hgw, ← hgw, h.symm_apply_apply, h.symm_apply_apply, hE]
  have gs : Function.Surjective gm := gsurj
  intro v v'
  refine Int.cast_injective (α := ℝ)
    ((im_eq_EF Λ.A (hT₀ w hw') h.symm.toLinearMap hH (fun n m => ?_) (fun m m' => ?_) _ _).symm.trans (hD v v'))
  · obtain ⟨t, ht, -⟩ := hξ (n.comp Λ.eX.symm.toAddEquiv.toAddMonoidHom).toIntLinearMap
    replace ht : ∀ v', -(Fu.Di Ha.i).EF t v' = n (Λ.eX.symm (Ha.y v')) := ht
    obtain ⟨hy, hs⟩ := (Ha.riemann t).1 fun v' hv' => by simpa [hv'] using ht v'
    have e : gm t = AnArc.La.mk 0 n 0 := hext _ _ (by rw [hgy, hy]; exact (map_zero Λ.eX).symm) (by
      rw [hgP]
      refine eq_of_ex₀_smul Λ.toGtDict fun s => ?_
      obtain ⟨x, hx, hx'⟩ := hs s
      rw [← map_smul h, hh]
      refine TorusExt.IsTorusPtF.unique ((TorusExt.isTorusPtF_iff_isTorusPt _ _).2 hx)
        ((TorusExt.isTorusPtF_iff_isTorusPt _ _).2 ?_)
      convert Λ.toGtDict.isTorusPt_ex₀ (v := s • Λ.A.P0 (AnArc.La.mk 0 n 0)) (by simp) using 2 with y
      obtain ⟨v', rfl⟩ := Ha.y_onto y
      rw [hx', ← mul_neg, ← Int.cast_neg, ht]
      simp)
    obtain ⟨v', rfl⟩ := gs m
    rw [← e]
    refine (hD t v').trans (congrArg _ ?_)
    rw [e, AnArc.EF_n_left, ← neg_neg ((Fu.Di Ha.i).EF t v'), ht, ← hgy, GtAn₀.y_apply, LinearEquiv.symm_apply_apply]
  · obtain ⟨v, hv⟩ := gs (AnArc.La.mk 0 0 m)
    obtain ⟨v', hv'⟩ := gs (AnArc.La.mk 0 0 m')
    have k := im_hermForm_eq Ha hK.laws hK.laws2 hP Λ.u Λ.isAH (LinearMap.snd ℂ _ _ ∘ₗ h.toLinearMap)
      (fun z => by rw [← hh]; exact (Λ.toGtDict.ex₀_b_left _).symm)
      (fun v hv => by
        have : (gm v).y = 0 := Λ.eX.injective (by rw [map_zero, ← hv]; exact hgy v)
        refine Λ.lam_eq.ge ?_
        change (h (Ha.P₀ v)).2 ∈ _
        rw [← hgP, AnArc.degeneratingTori_basePeriodMap_snd, this, map_zero, zero_add]
        exact (gm v).l.2)
      (v₁ := v) (v₂ := v') (by rw [← hgy, hv]; exact map_zero Λ.eX) (by rw [← hgy, hv']; exact map_zero Λ.eX)
    change (hermForm _ (h (Ha.P₀ v)).2 (h (Ha.P₀ v')).2).im = _ at k
    rw [← hgP, ← hgP, hv, hv', AnArc.degeneratingTori_basePeriodMap_snd, AnArc.degeneratingTori_basePeriodMap_snd, AnArc.La.mk_y, AnArc.La.mk_y, map_zero, zero_add,
      zero_add] at k
    rw [AnArc.EF_l_l, ← hv, ← hv']
    exact (hD v v').trans k.symm
end GlobalTheory.ArcCompare
