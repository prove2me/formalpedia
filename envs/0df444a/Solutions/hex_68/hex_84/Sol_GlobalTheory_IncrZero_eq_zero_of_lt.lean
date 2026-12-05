-- Prove2me | solution 1 for GlobalTheory.IncrZero.eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T22:49:38.039482+00:00
-- url     : https://prove2.me/submissions/3d0e3f1d-585c-4d4b-a366-b06092f1184f

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_a9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocalRingTrivSqZeroExt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
import Theorems.hex_f0.hex_76.Thm_GlobalTheory_IncrZero_isReduced_tring
import Theorems.hex_ed.hex_95.Thm_GlobalTheory_IncrZero_exists_tring_inj
import Theorems.hex_bb.hex_b2.Thm_GlobalTheory_IncrZero_exists_lift
import Theorems.hex_9c.hex_87.Thm_GlobalTheory_IncrZero_poly_mem
import Theorems.hex_77.hex_60.Thm_GlobalTheory_IncrZero_isReduced_poly
import Theorems.hex_b0.hex_0e.Thm_GlobalTheory_IncrZero_isReduced_laurent
import Theorems.hex_ea.hex_aa.Thm_GlobalTheory_IncrZero_trunc_T_mul_aeval
import Theorems.hex_a2.hex_d7.Thm_GlobalTheory_IncrZero_unit_zpow_eq_laurent_T_of_eq_T_one
import Theorems.hex_ab.hex_02.Thm_GlobalTheory_IncrZero_swpM_mul_swpInv
import Theorems.hex_b8.hex_c8.Thm_GlobalTheory_IncrZero_triM_mul_swpM
import Theorems.hex_7d.hex_49.Thm_GlobalTheory_IncrZero_uniM_mul_neg
import Theorems.hex_4a.hex_f6.Thm_GlobalTheory_IncrZero_uniM_zero
import Theorems.hex_10.hex_4d.Thm_GlobalTheory_IncrZero_uniM_map
import Theorems.hex_07.hex_4c.Thm_GlobalTheory_IncrZero_swpM_map
import Theorems.hex_98.hex_86.Thm_GlobalTheory_IncrZero_triM_lower
import Theorems.hex_0b.hex_2b.Thm_GlobalTheory_IncrZero_triM_diag
import Theorems.hex_a2.hex_c8.Thm_GlobalTheory_IncrZero_upd_map
import Theorems.hex_b3.hex_eb.Thm_GlobalTheory_IncrZero_upd_mul
import Theorems.hex_f3.hex_71.Thm_GlobalTheory_IncrZero_upd_one
import Theorems.hex_4f.hex_c3.Thm_GlobalTheory_IncrZero_upd_det
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_96.hex_3a.Thm_GlobalTheory_ArcQ_frChg_exists_unique_units
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_9a.hex_79.Thm_GlobalTheory_FlagTan_exists_frMap
import Theorems.hex_5f.hex_f5.Thm_GlobalTheory_FlagTan_exists_lift
import Theorems.hex_54.hex_55.Thm_GlobalTheory_FlagTan_frMap_comp
import Theorems.hex_f9.hex_89.Thm_GlobalTheory_FlagTan_frMap_id
import Theorems.hex_6a.hex_e7.Thm_GlobalTheory_FlagTan_frMap_iff_frChg
import Theorems.hex_11.hex_e9.Thm_GlobalTheory_FlagTan_frMap_of_comp
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_FlagTan_fst_dir
import Theorems.hex_5c.hex_f0.Thm_GlobalTheory_FlagTan_snd_dir
import Theorems.hex_02.hex_f5.Thm_GlobalTheory_FrameEval_ChartCover_exists_lift
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_ae.hex_ff.Thm_GlobalTheory_Frames_Glue_exists_lift
import Theorems.hex_f7.hex_ad.Thm_GlobalTheory_Frames_frBor_iff_frChg
import Theorems.hex_8a.hex_06.Thm_GlobalTheory_Frames_frChg_calculus
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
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
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.FlagTan.fst_dir
attribute [local simp] GlobalTheory.FlagTan.snd_dir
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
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
open GlobalTheory GlobalTheory.IncrZero
open Formalism.L2.Pj LaurentPolynomial
open Classical
open AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames GlobalTheory.FlagTan GlobalTheory.AllWt LaurentPolynomial
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
set_option maxHeartbeats 2000000
namespace GlobalTheory.IncrZero
theorem _root_.solution (Xo : Moduli Dw l) (c : Coeff l) (e : Ix Dw → ℤ) (τ : E →+* ℂ) (i j : Fin (Dw.mult τ))
    (hij : i < j) (he : e (some ⟨τ, i⟩) < e (some ⟨τ, j⟩)) (f : Rul Xo c) (hf : f ∈ secZ Xo c e) : f = 0 := by
  funext p y0
  show f p y0 = 0
  have hne : i ≠ j := hij.ne
  haveI := isReduced_tring p
  haveI : IsReduced (Polynomial p.R) := isReduced_poly
  haveI : IsReduced (LaurentPolynomial p.R) := isReduced_laurent

  obtain ⟨r1, χ1, hχ1, hC1, hX1⟩ :=
    exists_tring_inj p (IsScalarTower.toAlgHom c.F p.R (Polynomial p.R)) (fun _ : Unit => Polynomial.X)
  obtain ⟨α1, hα1⟩ := exists_lift χ1 hχ1 _ hC1
  obtain ⟨x1, hx1⟩ := hX1 ()
  replace hx1 : χ1 x1 = Polynomial.X := hx1
  let ev0 : r1.R →ₐ[c.F] p.R := ((Polynomial.aeval (0 : p.R)).restrictScalars c.F).comp χ1
  have hev0 : ∀ a, ev0 (α1 a) = a := fun a => by simp [ev0, hα1]
  have hevx : ev0 x1 = 0 := by simp [ev0, hx1]
  obtain ⟨y1, hy1⟩ := exists_frMap α1 y0
  obtain ⟨yX, hyX⟩ := (GlobalTheory.ArcQ.frChg_exists_unique_units E H Dw l Xo c r1.R (upd τ (uniM i j x1)) 1 y1).1
    (upd_det τ (Matrix.isUnit_det_of_right_inverse (uniM_mul_neg hne x1))) isUnit_one

  have h0 : f p y0 = ev0 (f r1 yX) := by
    have hb : FrMap ev0 y1 y0 := frMap_of_comp hy1 (frMap_id y0) hev0
    obtain ⟨z, hz⟩ := exists_frMap ev0 yX
    have hc := (frMap_iff_frChg hyX hb).1 hz
    rw [upd_map, uniM_map, hevx, uniM_zero, map_one, upd_one] at hc
    have hzy : z = y0 := (GlobalTheory.ArcQ.frChg_exists_unique_units E H Dw l Xo c p.R (fun _ => 1) 1 y0).2.1 z y0 hc
      ((frChg_calculus E H Dw l Xo c p.R).2.1 y0)
    rw [← hzy]
    exact hf.1 r1 p ev0 yX z hz

  obtain ⟨r2, χ2, hχ2, hC2, hT2⟩ := exists_tring_inj p (IsScalarTower.toAlgHom c.F p.R (LaurentPolynomial p.R))
    ![(T 1 : LaurentPolynomial p.R), T (-1)]
  have hCr : ∀ a : p.R, LaurentPolynomial.C a ∈ χ2.range := fun a => by
    rw [C_eq_algebraMap]; exact hC2 a
  obtain ⟨α2, hα2⟩ := exists_lift χ2 hχ2 ((Polynomial.toLaurentAlg.restrictScalars c.F).comp χ1) (fun a => by
    have := poly_mem (Polynomial.toLaurent) χ2.range (fun b => by rw [Polynomial.toLaurent_C]; exact hCr b)
      (by rw [Polynomial.toLaurent_X]; exact hT2 0) (χ1 a)
    simpa [Polynomial.toLaurentAlg_apply] using this)
  obtain ⟨β, hβ⟩ := exists_lift χ2 hχ2
    (((Polynomial.aeval (T (-1) : LaurentPolynomial p.R)).restrictScalars c.F).comp χ1) (fun a => by
    have := poly_mem (Polynomial.aeval (T (-1) : LaurentPolynomial p.R)).toRingHom χ2.range
      (fun b => by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_C]; exact hC2 b)
      (by simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X]; exact hT2 1) (χ1 a)
    simpa using this)
  replace hα2 : ∀ a, χ2 (α2 a) = Polynomial.toLaurent (χ1 a) := fun a => by
    rw [hα2]; simp [Polynomial.toLaurentAlg_apply]
  replace hβ : ∀ a, χ2 (β a) = Polynomial.aeval (T (-1) : LaurentPolynomial p.R) (χ1 a) := fun a => by
    rw [hβ]; simp
  set x2 := α2 x1 with hx2d
  set ξ2 := β x1 with hξ2d
  have hx2 : χ2 x2 = T 1 := by rw [hx2d, hα2, hx1, Polynomial.toLaurent_X]
  have hξ2 : χ2 ξ2 = T (-1) := by rw [hξ2d, hβ, hx1, Polynomial.aeval_X]
  have hxξ : x2 * ξ2 = 1 := hχ2 (by rw [map_mul, hx2, hξ2, ← T_add, map_one]; simp [T_zero])
  let ux : (r2.R)ˣ := ⟨x2, ξ2, hxξ, by rw [mul_comm]; exact hxξ⟩

  obtain ⟨y2, hy2⟩ := exists_frMap α2 y1
  have hy2' : FrMap (α2.comp α1) y0 y2 := frMap_comp hy1 hy2 fun _ => rfl
  have hyβ : FrMap β y1 y2 := frMap_of_comp hy1 hy2' fun a => hχ2 (by
    rw [AlgHom.comp_apply, hβ, hα2, hα1, IsScalarTower.coe_toAlgHom', Polynomial.algebraMap_eq, Polynomial.aeval_C,
      Polynomial.toLaurent_C, C_eq_algebraMap])
  obtain ⟨yX2, hyX2⟩ := exists_frMap α2 yX
  have hc2 := (frMap_iff_frChg hyX hy2).1 hyX2
  rw [upd_map, uniM_map, map_one] at hc2
  obtain ⟨yW, hyW⟩ := (GlobalTheory.ArcQ.frChg_exists_unique_units E H Dw l Xo c r1.R (upd τ (swpM i j x1)) 1 y1).1
    (upd_det τ (Matrix.isUnit_det_of_right_inverse (swpM_mul_swpInv hne x1))) isUnit_one
  obtain ⟨yw, hyw⟩ := exists_frMap β yW
  have hcw := (frMap_iff_frChg hyW hyβ).1 hyw
  rw [upd_map, swpM_map, map_one] at hcw
  have hct : FrChg (upd τ (triM i j x2 ξ2)) 1 yw yX2 := by
    refine ((frChg_calculus E H Dw l Xo c r2.R).1 _ _ _ _ y2 yw yX2 hcw).2 ?_
    rw [upd_mul, triM_mul_swpM hne _ _ hxξ, one_mul]
    exact hc2

  let t : Ix Dw → (r2.R)ˣ := fun k =>
    if k = some ⟨τ, i⟩ then ux else if k = some ⟨τ, j⟩ then -ux⁻¹ else 1
  have hbor : FrBor t yw yX2 := by
    refine (frBor_iff_frChg yw yX2 t).2 ⟨upd τ (triM i j x2 ξ2), fun τ' k l hkl => ?_, fun τ' k => ?_, ?_⟩
    · by_cases h : τ' = τ
      · subst h; simp only [upd, Function.update_self]; exact triM_lower hij _ _ k l hkl
      · simp only [upd, Function.update_of_ne h]; exact Matrix.one_apply_ne hkl.ne
    · by_cases h : τ' = τ
      · subst h
        simp only [upd, Function.update_self, triM_diag hne, t, Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq,
          true_and]
        split_ifs <;> simp [ux]
      · simp only [upd, Function.update_of_ne h, t, Option.some.injEq, Sigma.mk.inj_iff, h, false_and, if_false,
          Units.val_one, Matrix.one_apply_eq]
    · have : ((t none : (r2.R)ˣ) : r2.R) = 1 := by simp [t]
      rw [this]; exact hct
  have hw := hf.2 r2 t yw yX2 hbor
  have hprod : (∏ k, t k ^ e k) = ux ^ e (some ⟨τ, i⟩) * (-ux⁻¹) ^ e (some ⟨τ, j⟩) := by
    have hab : (some ⟨τ, i⟩ : Ix Dw) ≠ some ⟨τ, j⟩ := by simp [hne]
    rw [Fintype.prod_eq_mul _ _ hab (fun k hk => by simp [t, hk.1, hk.2])]
    simp [t, hab.symm]
  have hpow : ∀ n : ℤ, χ2 ((ux ^ n : (r2.R)ˣ) : r2.R) = T n := fun n => by
    have h1 : χ2 ((ux ^ n : (r2.R)ˣ) : r2.R) =
        ((Units.map (χ2 : r2.R →* LaurentPolynomial p.R) ux ^ n : (LaurentPolynomial p.R)ˣ) : LaurentPolynomial p.R) := by
      rw [← map_zpow, Units.coe_map]; simp
    rw [h1]
    exact unit_zpow_eq_laurent_T_of_eq_T_one _ (by rw [Units.coe_map]; simpa using hx2) n
  have hX2v : f r2 yX2 = α2 (f r1 yX) := hf.1 r1 r2 α2 yX yX2 hyX2
  have hwv : f r2 yw = β (f r1 yW) := hf.1 r1 r2 β yW yw hyw
  have hm : 0 < e (some ⟨τ, j⟩) - e (some ⟨τ, i⟩) := by omega
  have hψ : χ1 (f r1 yX) = 0 := by
    rw [← Polynomial.trunc_toLaurent (χ1 (f r1 yX)), ← hα2, ← hX2v, hw, hprod, hwv, map_mul, hβ]
    rcases Int.even_or_odd (e (some ⟨τ, j⟩)) with hb | hb
    · rw [Even.neg_zpow hb, inv_zpow', ← zpow_add, ← sub_eq_add_neg, hpow, ← neg_sub]
      exact trunc_T_mul_aeval _ hm _
    · rw [Odd.neg_zpow hb, mul_neg, Units.val_neg, map_neg, neg_mul, map_neg, inv_zpow', ← zpow_add,
        ← sub_eq_add_neg, hpow, ← neg_sub, trunc_T_mul_aeval _ hm, neg_zero]
  have hzero : f r1 yX = 0 := hχ1 (by rw [hψ, map_zero])
  rw [h0, hzero, map_zero]
end GlobalTheory.IncrZero
