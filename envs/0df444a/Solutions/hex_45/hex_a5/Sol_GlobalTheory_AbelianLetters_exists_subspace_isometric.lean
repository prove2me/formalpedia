-- Prove2me | solution 1 for GlobalTheory.AbelianLetters.exists_subspace_isometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:29:43.334526+00:00
-- url     : https://prove2.me/submissions/c5dd2c98-3454-48d8-a4c6-a5e86fac5b77

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcModelWitnessExtensionStatement
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_04.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsBigOPowIffIteratedFDerivEqZero
import Definitions.hex_65.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertTrivialOfNowhereVanishing
import Definitions.hex_9d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCharacterRatioExpMulStatement
import Definitions.hex_9e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioDifferentiableAtOriginStatement
import Definitions.hex_2c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorPowScaleInvEqStatement
import Definitions.hex_66.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivTorusCoordinateRatioEqZeroOfTangentStatement
import Definitions.hex_54.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioEqTorusCoordOverOriginStatement
import Definitions.hex_1c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsLinearLiftAdditiveHolomorphicAbelianStatement
import Definitions.hex_52.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEntireUnitAppellHumbertFrameRatioStatement
import Definitions.hex_c5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FactorCommutatorEqOfNonvanishingStatement
import Definitions.hex_94.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaCharOffNeZeroDifferentiableQuasiPeriodicStatement
import Definitions.hex_4e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemRealSpanPeriodsOfCharacterKernelStatement
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Theorems.hex_80.hex_9a.Thm_GlobalTheory_AbelianLetters_mulVec_period
import Theorems.hex_24.hex_44.Thm_GlobalTheory_AbelianLetters_surjective_mulVec
import Theorems.hex_60.hex_4f.Thm_GlobalTheory_AbelianLetters_re_hermForm_eq
import Theorems.hex_9d.hex_4a.Thm_GlobalTheory_AbelianLetters_im_eq_neg_omega
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_00.hex_82.Thm_GlobalTheory_AbelianLetters_b_add
import Theorems.hex_6a.hex_b9.Thm_GlobalTheory_AbelianLetters_tf_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_93.hex_fd.Thm_GlobalTheory_AppellHumbertTrivial_hermForm_swap
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d3.hex_00.Thm_GlobalTheory_ArcQ_holArc_nilpotent
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_e1.hex_33.Thm_GlobalTheory_Doubling_eq_cexp_fderiv_of_map_add
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_fe.hex_07.Thm_GlobalTheory_PeriodCompare_isTypeFn_of_isPeriod
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_06.hex_44.Thm_GlobalTheory_T_arc_model_witness_extension
import Theorems.hex_82.hex_37.Thm_GlobalTheory_T_exists_entire_unit_appellHumbert_frame_ratio
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_T_exists_linearLift_additiveHolomorphic_abelian
import Theorems.hex_37.hex_d9.Thm_GlobalTheory_T_exists_nonvanishing_multiplicative_ratio
import Theorems.hex_ab.hex_a3.Thm_GlobalTheory_T_factor_exponent_commutator_eq_of_quasiPeriodic
import Theorems.hex_1a.hex_99.Thm_GlobalTheory_T_fderiv_torusCoordinateRatio_eq_zero_of_tangent
import Theorems.hex_7b.hex_4d.Thm_GlobalTheory_T_mem_realSpan_periods_of_character_kernel
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_T_tangentVector_pow_scale_inv_eq
import Theorems.hex_81.hex_4f.Thm_GlobalTheory_T_torusCoordinateRatio_differentiableAt_origin
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_T_torusCoordinateRatio_eq_torusCoord_over_origin
import Theorems.hex_8f.hex_f3.Thm_GlobalTheory_ThetaOverField_nonzero_generates
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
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
import Theorems.hex_38.hex_79.Thm_P2M_GlobalTheory_T_thetaCharOff_ne_zero_differentiable_quasiPeriodic__89af94ae486b
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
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
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
open GlobalTheory GlobalTheory.AbelianLetters
open AppellHumbertTrivial
namespace GlobalTheory.AbelianLetters
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (a : ArcIn Dw l β ℂ (σ.comp β)) (χ : Sp (PowerSeries ℂ) ⟶ Y.X) (W : Wit Y a χ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (Fu : FamilyUnif Xo (σ.comp (IntermediateField.inclusion c.le).toRingHom) ty) (Ha : HolArc Y σ a χ W Fu) (n' : ℕ) (sB : ∀ Tt : Over (Sp ℂ), (Tt ⟶ a.D₀.P.A) → Out.GtPt a.D₀ Tt), 0 < n' → (∀ Tt b, (sB Tt b).b = b ^ n') → (∀ Tt b b', Out.GtPt.IsAdd (sB Tt b) (sB Tt b') (sB Tt (b * b'))) → (∀ (Tt Tt' : Over (Sp ℂ)) (h : Tt' ⟶ Tt) b, Out.GtPt.IsPull h.left (sB Tt b) (sB Tt' (h ≫ b))) → ∃ V : Submodule ℂ (Fin g → ℂ), (∀ z ∈ V, z ∈ Submodule.span ℝ {p | ∃ v, Ha.y v = 0 ∧ p = Ha.P₀ v}) ∧ ∀ (v : epsR ℂ ⟶ a.D₀.P.A) (ν : Out.GtPt a.D₀ (epsR ℂ)) (z : Fin g → ℂ), IsTangent v → Out.GtPt.IsPull (spMap (epsScaleR ((n' : ℂ)⁻¹))) (sB (epsR ℂ) v) ν → AnVec Ha ν z → z ∈ V ∧ ∀ (w : ℂ) (Hm : Matrix (Fin g) (Fin g) ℂ) (x : ℝ), Ha.T < w.im → IsRiem Fu Ha.i (Ha.Pw w) Hm → Arch.IsLieNormAt a.D₀.P v (RingHom.id ℂ) x → x = Real.log (Real.pi * (hermForm Hm z z).re) / 2 := by
  intro hL hL2 E _ _ _ H Dw l Xo c σ _ _ O _ β Y a χ W g ty Fu Ha n sB hn hb hadd hpull
  have hT : Ha.T < ((Ha.T + 1 : ℝ) * Complex.I).im := by simp
  have hty : IsTypeFn H Dw.p Dw.q ty := by
    rw [← (Fu.sig Ha.i).1, ← (Fu.sig Ha.i).2]
    exact PeriodCompare.isTypeFn_of_isPeriod (Ha.period _ hT)
  obtain ⟨th, hth⟩ := (ThetaOverField.nonzero_generates hL hL2 ℂ a.D₀ ⟨fun _ => 0, fun _ _ => by simp⟩).2.2
  obtain ⟨Θ⟩ := T.arc_model_witness_extension hL hL2 E H Dw l Xo c σ O β Y a χ W g ty Fu Ha hty th hth
  obtain ⟨nn, hN, -, -, hnn, -, -⟩ := holArc_nilpotent E H Dw l Xo c σ O β Y a χ W g ty Fu Ha
  have hP : ∀ w v, Ha.y v = 0 → Ha.Pw w v = Ha.P₀ v := fun w v hv => by
    rw [Ha.Pw_eq, hN, hnn v hv, map_zero, smul_zero, add_zero]
  obtain ⟨u, hu, hu0, hum⟩ := T.exists_nonvanishing_multiplicative_ratio a.D₀ g n Ha.ex₀ sB hb hadd hpull Ha.add
  have hud := T.torusCoordinateRatio_differentiableAt_origin a.D₀ g n Ha.ex₀ _ (hb _ _) Ha.add Ha.hol_b Ha.hol_chi u hu
  have hu1 : ∀ x, u x 0 = 1 := fun x => mul_left_cancel₀ (hu0 x 0) (by simpa using (hum x 0 0).symm)
  have hue : ∀ x z, u x z = Complex.exp (fderiv ℂ (u x) 0 z) := fun x =>
    Doubling.eq_cexp_fderiv_of_map_add (hud x) (hu0 x 0) (hum x)
  obtain ⟨hz1, htor⟩ := T.torusCoordinateRatio_eq_torusCoord_over_origin a.D₀ g n Ha.ex₀ sB hb hadd hpull Ha.add
  let p : ℂ → (Fin g ⊕ Fin g → ℤ) →+ (Fin g → ℂ) := fun w => (Ha.Pw w).comp Θ.bas.toAddMonoidHom
  have hp : ∀ w v, p w v = Ha.Pw w (Θ.bas v) := fun _ _ => rfl
  let V : Submodule ℂ (Fin g → ℂ) := ⨅ x, LinearMap.ker (fderiv ℂ (u x) 0).toLinearMap
  have hV : ∀ z ∈ V, z ∈ Submodule.span ℝ {p | ∃ v, Ha.y v = 0 ∧ p = Ha.P₀ v} := by
    intro z hz
    refine Submodule.span_mono ?_ (T.mem_realSpan_periods_of_character_kernel g n Θ.S Θ.h (Θ.τ _) (p _)
      (fun k => (fderiv ℂ (u (Ha.y (Θ.bas (Pi.single (.inr k) 1)))) 0).toLinearMap) hn (Θ.pos _ hT).2 (Θ.per _)
      (fun k hk k' hk' s => ?_) (fun v hv k hk => ?_) z fun k _ => (Submodule.mem_iInf _).1 hz _)
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, (Θ.ker v).2 hv, hP _ _ ((Θ.ker v).2 hv)⟩
    · obtain ⟨hy, hs⟩ := (Ha.riemann (Θ.bas (Pi.single (.inl k') 1))).1 ((Θ.orth _).2 ⟨fun k => by simp, fun k hk => by
        rw [Pi.single_eq_of_ne]
        rintro ⟨rfl⟩
        exact hk hk'⟩)
      obtain ⟨x₁, h₁, -⟩ := hs s
      obtain ⟨x₂, h₂, h₃⟩ := hs (n * s)
      rw [mul_smul] at h₂
      rw [hp, hP _ _ hy]
      refine (hue _ _).symm.trans ((htor u hu _ _ h₁.1 h₂ _).trans ((h₃ _).trans ?_))
      rw [Θ.sympl]
      congr 1
      by_cases e : k' = k
      · subst e
        simp [omegaStd, Pi.single_apply]
      · simp [omegaStd, Pi.single_apply, e, Ne.symm e]
    · have hy := (Θ.ker v).2 hv
      rw [hp, hP _ _ hy]
      refine (hue _ _).symm.trans (htor u hu _ _ ((Ha.ker _).2 ⟨_, hy, rfl⟩).1 (hz1 _ ((Ha.ker _).2 ⟨n • Θ.bas v, ?_, ?_⟩)) _)
      · rw [map_nsmul, hy, smul_zero]
      · rw [map_nsmul, Nat.cast_smul_eq_nsmul]
  refine ⟨V, hV, fun v ν z hv hν hz => ?_⟩
  have hνb : ν.b.left = v.left := by rw [hν.1, hb, T.tangentVector_pow_scale_inv_eq _ v n hn hv]
  have hd : IsDerivAt0 (fun z => (show Sp ℂ ⟶ _ from (Ha.ex₀ z).b.left)) z v.left := hνb ▸ hz.1
  have hzV : z ∈ V := (Submodule.mem_iInf _).2 fun x =>
    T.fderiv_torusCoordinateRatio_eq_zero_of_tangent a.D₀ g n Ha.ex₀ sB hb hadd hpull Ha.add Ha.hol_b Ha.hol_chi hn u hu hud hu1 v ν z hν hd hz.2 x
  refine ⟨hzV, ?_⟩
  rintro w Hm x hw hR ⟨P', φ, wL, η', hφ, hwL, hη, uu, Hm', χ', z', hAH, hD, rfl⟩
  have hη' : η'.left ≫ φ = v.left := by
    have e : dualMap (RingHom.id ℂ) = RingHom.id _ := RingHom.ext fun z => TrivSqZeroExt.inl_fst_add_inr_snd_eq z
    rw [hη, e]
    exact (congrArg (· ≫ v.left) (Spec.map_id _)).trans (Category.id_comp _)
  have hid : (fun z => 𝟙 (Sp ℂ) ≫ (show Sp ℂ ⟶ _ from (Ha.ex₀ z).b.left)) = fun z => (show Sp ℂ ⟶ _ from (Ha.ex₀ z).b.left) :=
    funext fun z => Category.id_comp _
  obtain ⟨F, hF, hFΛ, hFd⟩ := T.exists_linearLift_additiveHolomorphic_abelian a.D₀.P P' φ hφ uu g (Out.TF (R := ℂ) ℂ) (𝟙 (Sp ℂ))
    ((Category.id_comp _).trans tf_hom) (fun z => (Ha.ex₀ z).b) (b_add Ha.add) (hid ▸ Ha.hol_b)
  obtain rfl : z' = F z := hFd z z' η' (by rw [hη']; exact hid ▸ hd) hD
  obtain ⟨fr, f₁, f₂, f₃, -, f₅⟩ := Θ.onB w hw
  obtain ⟨ρ, r₁, r₂, r₃⟩ := T.exists_entire_unit_appellHumbert_frame_ratio P'.A _ a.D₀.P.L P'.L a.D₀.P.isLB P'.isLB φ wL hwL g _ uu Hm' χ' hAH _ F
    (fun z => (hF z).trans (Category.id_comp _)) fr th _ f₁ f₂ f₃ f₅
  obtain ⟨t₁, t₂, t₃⟩ := T.thetaCharOff_ne_zero_differentiable_quasiPeriodic' g Θ.S (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.pos w hw).1 (Θ.pos w hw).2 Θ.half₁ Θ.half₂ Θ.c₁_S
  have hfac : ∀ v, Ha.y (Θ.bas v) = 0 → ∃ a₁ b₁ : ℂ, a₁ ≠ 0 ∧
      (∀ z, Θ.κ * thetaCharOff Θ.S (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h.mulVec (z + p w v)) =
        a₁ * Complex.exp (dotForm Θ.h (fun i => (v (.inr i) : ℂ)) z) *
          (Θ.κ * thetaCharOff Θ.S (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h.mulVec z))) ∧
      ∀ z, Θ.κ * thetaCharOff Θ.S (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h.mulVec (z + p w v)) * ρ (z + p w v) =
        b₁ * Complex.exp (piHerm Hm' F (F (p w v)) z) *
          (Θ.κ * thetaCharOff Θ.S (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h.mulVec z) * ρ z) := by
    intro v hy
    obtain ⟨a₁, ha₁, ha⟩ := t₃ (fun i => v (.inl i)) (fun i => v (.inr i)) ((Θ.ker v).1 hy)
    have hl : F (p w v) ∈ uu.Λ := hFΛ _ ((Ha.ker _).2 ⟨_, hy, hP _ _ hy⟩).1
    refine ⟨a₁, χ' ⟨_, hl⟩ * Complex.exp (Real.pi / 2 * hermForm Hm' (F (p w v)) (F (p w v))), ha₁, fun z => ?_,
      fun z => ?_⟩
    · rw [Matrix.mulVec_add, mulVec_period Θ.h (Θ.τ w) (p w) (Θ.per w), ha]
      simp only [dotForm, LinearMap.coe_mk, AddHom.coe_mk]
      ring
    · rw [r₃ _ ⟨_, hl⟩ rfl, Complex.exp_add]
      simp only [piHerm, LinearMap.coe_mk, AddHom.coe_mk]
      ring
  have hθ : (fun z => Θ.κ * thetaCharOff Θ.S (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h.mulVec z)) ≠ 0 := fun h0 => t₁ (funext fun y => by
    obtain ⟨z, rfl⟩ := surjective_mulVec Θ.h _ (fun k => (Θ.per w k).1) y
    exact (mul_eq_zero.1 (congrFun h0 z)).resolve_left Θ.κ_ne)
  have hθd : Differentiable ℂ (fun z => Θ.κ * thetaCharOff Θ.S (Θ.τ w) Θ.c₁ Θ.c₂ (Θ.h.mulVec z)) :=
    (t₂.comp (LinearMap.toContinuousLinearMap Θ.h.mulVecLin).differentiable).const_mul _
  have := re_hermForm_eq Hm Hm' F _ ?_ z (hV z hzV) (hV _ (V.smul_mem Complex.I hzV))
  · rw [← this]; rfl
  rintro _ ⟨v₁, h₁, rfl⟩ _ ⟨v₂, h₂, rfl⟩
  obtain ⟨v₁, rfl⟩ := Θ.bas.surjective v₁
  obtain ⟨v₂, rfl⟩ := Θ.bas.surjective v₂
  obtain ⟨a₁, b₁, ha₁, e₁, e₁'⟩ := hfac v₁ h₁
  obtain ⟨a₂, b₂, ha₂, e₂, e₂'⟩ := hfac v₂ h₂
  have hc := T.factor_exponent_commutator_eq_of_quasiPeriodic g _ ρ _ _ _ _ _ _ a₁ a₂ b₁ b₂ hθd hθ r₁ r₂ ha₁ ha₂ e₁ e₂ e₁' e₂'
  simp only [piHerm, dotForm, LinearMap.coe_mk, AddHom.coe_mk, mulVec_period Θ.h (Θ.τ w) (p w) (Θ.per w)] at hc
  rw [hermForm_swap hAH.1] at hc
  rw [← hP w _ h₁, ← hP w _ h₂, hR.2.2, Θ.sympl]
  exact im_eq_neg_omega _ (Θ.pos w hw).1 v₁ v₂ _ hc
end GlobalTheory.AbelianLetters
