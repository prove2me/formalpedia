-- Prove2me | solution 1 for GlobalTheory.HTLat.Model.exists_point_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:49:09.224837+00:00
-- url     : https://prove2.me/submissions/b2a81992-a287-45b0-81a0-cfcacae6098c

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_ff.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPowPolAVPowPolOf
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMatrixOrderActionOnPower
import Definitions.hex_c7.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPointGaussian
import Theorems.hex_56.hex_06.Thm_GlobalTheory_HTLat_Model_pairV_proj
import Theorems.hex_ea.hex_6e.Thm_GlobalTheory_HTLat_Model_gaussMat_star
import Theorems.hex_2c.hex_27.Thm_GlobalTheory_HTLat_Model_gaussBasis_apply
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AbLaw_FromCube_cube
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_e2.hex_f4.Thm_GlobalTheory_EigenSplit_isSplitting_iff_isUnit_det
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_85.hex_24.Thm_GlobalTheory_HTLat_Point_finrank_V
import Theorems.hex_7a.hex_c8.Thm_GlobalTheory_HTLat_Point_pairV_swap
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
import Theorems.hex_c6.hex_9a.Thm_GlobalTheory_MatrixRosati_exists_matrix_oAct
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete
import Theorems.hex_4d.hex_c5.Thm_GlobalTheory_PadicComplexHost_not_isUnit_p
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_03.hex_44.Thm_GlobalTheory_PsiSpread_Extends_cube
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_97.hex_49.Thm_GlobalTheory_WeilCube_IsRatio_rosati
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_a4.hex_40.Thm_GlobalTheory_exists_oAct_int
import Theorems.hex_b4.hex_c4.Thm_GlobalTheory_exists_powPolAV
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_19.hex_11.Thm_GlobalTheory_powPolOf_A
import Theorems.hex_0e.hex_f7.Thm_GlobalTheory_powPolOf_g
import Theorems.hex_17.hex_d7.Thm_GlobalTheory_powPol_A
import Theorems.hex_86.hex_af.Thm_GlobalTheory_powPol_g
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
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
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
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
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powPolOf_A
attribute [local simp] GlobalTheory.powPolOf_g
attribute [local simp] GlobalTheory.powPol_A
attribute [local simp] GlobalTheory.powPol_g
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat GlobalTheory.HTLat.Model
namespace GlobalTheory.HTLat.Model
theorem _root_.solution : ∃ (_ : Fact ¬IsUnit ((2 : ℕ) : 𝓞_ℂ_[2]))
    (_ : IsAdicComplete (Ideal.span {((2 : ℕ) : 𝓞_ℂ_[2])}) 𝓞_ℂ_[2]) (a₁ : Algebra ℤ_[2] 𝓞_ℂ_[2])
    (a₂ : Algebra ℤ_[2] ℂ_[2])
    (_ : @IsScalarTower ℤ_[2] 𝓞_ℂ_[2] ℂ_[2] a₁.toSMul Algebra.toSMul a₂.toSMul)
    (P : Point 2 (Valued.v : Valuation ℂ_[2] ℝ≥0) 𝓞_ℂ_[2] GaussianInt)
    (σ : Fin 2 → GaussianInt →+* 𝓞_ℂ_[2]),
    P.A.g = 2 ∧ Module.finrank ℂ_[2] P.V = 4 ∧ IsSplitting (embC ℂ_[2] σ) ∧
      (σ 0).comp (starRingEnd _) = σ 1 ∧ σ 0 ≠ σ 1 ∧ ∀ i, P.eigV (σ i) ≠ ⊥ := by
  let W : WeierstrassCurve ℤ_[2] := ⟨0, 0, 1, 0, 0⟩
  have hΔ : W.Δ = -27 := by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have : W.IsElliptic := ⟨by
    rw [hΔ, PadicInt.isUnit_iff, norm_neg]
    exact_mod_cast (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 27)).2 (by norm_num)⟩
  have hL : Out.Laws := GlobalTheory.firstFiveLaws.1
  obtain ⟨o, -⟩ := exists_oAct_int hL.cube _ (WeierstrassCurve.ellPolAV W)
  obtain ⟨A', pA, hg⟩ := GlobalTheory.exists_powPolAV _ (WeierstrassCurve.ellPolAV W) 2
  obtain ⟨rig, hrig⟩ := A'.rigid
  obtain ⟨m, -⟩ := MatrixRosati.exists_matrix_oAct _ _ A' 2 pA.toIsPowGrp pA.w pA.w_gen
    ⟨A'.L, rig, A'.isLB, hrig⟩ rfl (hL.cube _ A' _ rfl).1 ℤ o
  let og : A'.OAct GaussianInt :=
    { act := fun a => m.act (gaussMat a)
      hom := fun a => m.hom _
      map_one := by rw [map_one, m.map_one]
      map_mul := fun a b => by rw [map_mul, m.map_mul]
      map_add := fun a b => by rw [map_add, m.map_add]
      rosati := fun a => by rw [gaussMat_star]; exact m.rosati _ }
  obtain ⟨o', -⟩ := exists_oAct_polPull (spMap (padicIntHom 2)) _ og
  obtain ⟨ε⟩ : Nonempty (Eps 2 ℂ_[2]) := inferInstance
  letI a1 : Algebra ℤ_[2] 𝓞_ℂ_[2] := (padicIntHom 2).toAlgebra
  letI a2 : Algebra ℤ_[2] ℂ_[2] := ((algebraMap 𝓞_ℂ_[2] ℂ_[2]).comp (padicIntHom 2)).toAlgebra
  have hv := PadicComplexInt.integers 2
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ_[2]) two_pos
  obtain ⟨r, hr⟩ := hv.exists_of_le_one (r := z) (by
    have : (Valued.v z : ℝ≥0) ^ 2 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
    exact ((pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 this).le)
  have hr2 : r * r = ((-1 : ℤ) : 𝓞_ℂ_[2]) := hv.hom_inj (by rw [map_mul, hr, ← sq, hz]; simp)
  have hr2' : (-r) * (-r) = ((-1 : ℤ) : 𝓞_ℂ_[2]) := by rw [neg_mul_neg, hr2]
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  let σ : Fin 2 → GaussianInt →+* 𝓞_ℂ_[2] := ![Zsqrtd.lift ⟨r, hr2⟩, Zsqrtd.lift ⟨-r, hr2'⟩]
  have hs : IsSplitting (embC ℂ_[2] σ) := by
    rw [isSplitting_iff_isUnit_det _ gaussBasis, Matrix.det_fin_two]
    simp only [Matrix.of_apply, gaussBasis_apply.1, gaussBasis_apply.2, σ, embC]
    simp [Zsqrtd.lift_apply_apply, hr]
    intro h
    have hr' : (r : ℂ_[2]) = z := hr
    exact hz0 (by linear_combination (-1 / 2 : ℂ_[2]) * h - (1 / 2 : ℂ_[2]) * hr')
  have hc : (σ 0).comp (starRingEnd _) = σ 1 := by
    refine RingHom.ext fun a => ?_
    simp [σ, Zsqrtd.lift_apply_apply, starRingEnd_apply]
  have hc' : (σ 1).comp (starRingEnd _) = σ 0 := by
    refine RingHom.ext fun a => ?_
    simp [σ, Zsqrtd.lift_apply_apply, starRingEnd_apply]
  have tw : @IsScalarTower ℤ_[2] 𝓞_ℂ_[2] ℂ_[2] a1.toSMul Algebra.toSMul a2.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let P := ofGoodReduction hv ε _ o'
  have hg2 : P.A.g = 2 := hg
  have hV : Module.finrank ℂ_[2] P.V = 4 := by rw [Point.finrank_V, hg2]
  have hne : σ 0 ≠ σ 1 := fun h => absurd (hs.injective (a₁ := 0) (a₂ := 1) (by
    change (algebraMap _ _).comp (σ 0) = (algebraMap _ _).comp (σ 1); rw [h])) (by decide)
  refine ⟨⟨PadicComplexHost.not_isUnit_p 2⟩, PadicComplexHost.isAdicComplete 2, a1, a2, tw,
    P, σ, hg2, hV, hs, hc, hne, ?_⟩
  have hz1 : ∀ (i : Fin 2) (x : P.V), P.eigV (σ i) = ⊥ → proj hs P.actV i x = 0 := fun i x hi => by
    have h1 : proj hs P.actV i x ∈ P.eigV (σ i) := proj_mem hs P.actV i x
    rwa [hi] at h1

  have hdual : ∀ i k : Fin 2, (σ i).comp (starRingEnd _) = σ k → P.eigV (σ i) = ⊥ →
      P.eigV (σ k) = ⊥ := by
    intro i k hik hi
    refine eq_bot_iff.2 fun y hy => P.eq_of_pairV fun t => ?_
    have h0 : proj hs P.actV i (1 ⊗ₜ t) = 0 := hz1 i _ hi
    rw [P.pairV_swap, ← pairV_proj P hs i _ (hik ▸ hy), h0]
    simp
  have hboth : ¬ (P.eigV (σ 0) = ⊥ ∧ P.eigV (σ 1) = ⊥) := by
    rintro ⟨h0, h1⟩
    have : Subsingleton P.V := ⟨fun x y => by
      have hz : ∀ x : P.V, x = 0 := fun x => by
        rw [← sum_proj hs P.actV x, Fin.sum_univ_two,
          hz1 0 x h0,
          hz1 1 x h1, add_zero]
      rw [hz x, hz y]⟩
    rw [Module.finrank_zero_of_subsingleton] at hV
    exact absurd hV (by decide)
  intro i hi
  fin_cases i
  · exact hboth ⟨hi, hdual 0 1 hc hi⟩
  · exact hboth ⟨hdual 1 0 hc' hi, hi⟩
end GlobalTheory.HTLat.Model
