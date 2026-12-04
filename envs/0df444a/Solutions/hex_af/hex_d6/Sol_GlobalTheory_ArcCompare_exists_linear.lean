-- Prove2me | solution 1 for GlobalTheory.ArcCompare.exists_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:54:43.177384+00:00
-- url     : https://prove2.me/submissions/66b62911-5ed9-4e30-8eb0-19c5dfef320e

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_a8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSubspaceIsometric
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusProjPeriodZeroEqReal
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_15.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FamilyUniformisationFibreTheta
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicArcAgreesAnalyticDictionary
import Theorems.hex_72.hex_ba.Thm_P2M_GlobalTheory_ArcCompare_ex__eq_iff_char_998556e7b010
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_1d.hex_e1.Thm_GlobalTheory_AHWeil_tangent_and_weil_of_isAH
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_00.hex_82.Thm_GlobalTheory_AbelianLetters_b_add
import Theorems.hex_6a.hex_b9.Thm_GlobalTheory_AbelianLetters_tf_hom
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_e1.hex_33.Thm_GlobalTheory_Doubling_eq_cexp_fderiv_of_map_add
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_25.hex_fe.Thm_GlobalTheory_GtDict_hol_b
import Theorems.hex_a1.hex_be.Thm_GlobalTheory_GtDict_hol_chi
import Theorems.hex_d9.hex_07.Thm_GlobalTheory_GtDict_top_le_gtChart_iff
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_df.hex_fb.Thm_GlobalTheory_eq_zero_of_forall_smul_mem_countable
import Theorems.hex_24.hex_d9.Thm_GlobalTheory_existsUnique_linear_lift_of_isHolTo
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_frameProd_ne_zero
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
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_ef.hex_df.Thm_P2M_GlobalTheory_GtDict_ex__b_left_00b18c753a3f
import Theorems.hex_d7.hex_87.Thm_P2M_GlobalTheory_GtDict_ex__eq_iff_40bae620818f
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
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
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D₀ : Out.DegPre ℂ} [Module O D₀.X] {oa : D₀.OAct O} (d : GtDict D₀ oa)
namespace GlobalTheory.ArcCompare
theorem _root_.solution (hT : ThetaUnifAV) {g : ℕ} (ex : (Fin g → ℂ) → Out.GtPtF D₀ ℂ)
    (add : ∀ z z', (ex z).IsAdd (ex z') (ex (z + z')))
    (hol_b : IsHolTo Set.univ (fun z => (show Sp ℂ ⟶ _ from (ex z).b.left)))
    (hol_chi : ∀ x j, DifferentiableOn ℂ (fun z => chiVal (ex z) x j)
      {z | ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφ D₀ ℂ (ex z).b x) j}) :
    ∃ h : (Fin g → ℂ) →ₗ[ℂ] d.A.V, ∀ z, d.ex₀ (h z) = ex z := by
  obtain ⟨-, -, -, -, t1, t2, -⟩ := AHWeil.tangent_and_weil_of_isAH hT D₀.P _ d.u _ _ d.isAH
  let j₀ : 𝟙_ (Over (Sp ℂ)) ⟶ Out.TF (R := ℂ) ℂ :=
    Over.homMk (𝟙 (Sp ℂ)) ((Category.id_comp _).trans AbelianLetters.tf_hom)
  have hj : ∀ z, (j₀ ≫ (ex z).b).left = (show Sp ℂ ⟶ _ from (ex z).b.left) := fun z => Category.id_comp _
  obtain ⟨F, hF, -⟩ := existsUnique_linear_lift_of_isHolTo D₀.P.A D₀.P.isAb D₀.P.L _ g d.u t1 t2
    (fun z => j₀ ≫ (ex z).b) (fun z w => by rw [AbelianLetters.b_add add, MonObj.comp_mul])
    (by simpa only [hj] using hol_b)
  have hb : ∀ z l, (d.ex₀ (l, F z)).b = (ex z).b := fun z l =>
    Over.OverMorphism.ext ((d.ex₀_b_left _).trans ((congrArg (·.left) (hF z)).trans (hj z)))
  have hv : ∀ z, ∃ l, d.ex₀ (l, F z) = ex z := fun z => by
    obtain ⟨v, hv⟩ := d.onto (ex z)
    have e : d.u.ex v.2 = d.u.ex (F z) := Over.OverMorphism.ext
      ((d.ex₀_b_left v).symm.trans (Eq.trans (by rw [hv, hb]) (d.ex₀_b_left (0, F z))))
    have hm : v.2 - F z ∈ d.A.abelian₂ := by
      refine d.lam_eq.le ((d.u.ker _).1 ?_)
      have := d.u.ex_add (v.2 - F z) (F z)
      rw [sub_add_cancel, e] at this
      exact right_eq_mul.1 this
    refine ⟨(v - d.A.P0 (AnArc.La.mk 0 0 ⟨_, hm⟩)).1, Eq.trans (Eq.symm ?_) hv⟩
    refine (d.ex₀_eq_iff _ _).2 ⟨AnArc.La.mk 0 0 ⟨_, hm⟩, rfl, Prod.ext (by simp) (by simp)⟩
  choose l hl using hv
  have hmul : ∀ x z z', eTwoPi (l (z + z') x) = eTwoPi (l z x) * eTwoPi (l z' x) := fun x z z' => by
    have h := d.add (l z, F z) (l z', F z')
    rw [hl, hl, Prod.mk_add_mk, ← map_add] at h
    rw [(ex₀_eq_iff_char d _ _ _).1 ((hl _).trans (TorusExt.isAdd_unique (add z z') h)) x, AddMonoidHom.add_apply,
      AnArc.e_add]
  have hd : ∀ x, DifferentiableAt ℂ (fun z => eTwoPi (l z x)) 0 := fun x => by
    choose j hj using fun k : Fin 4 =>
      exists_chart_complexPoint D₀.P.isLB (d.u.ex (![d.A.ct x + F 0, d.A.ct x, F 0, 0] k)).left
    have hFd : Differentiable ℂ F := (LinearMap.toContinuousLinearMap F).differentiable
    have hS : ∀ z, ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφ D₀ ℂ (ex z).b (d.eX x)) j ↔
        ∀ k, ⊤ ≤ (d.u.ex (![d.A.ct x + F z, d.A.ct x, F z, 0] k)).left ⁻¹ᵁ D₀.P.L.U (j k) := fun z => by
      rw [← hb z 0]
      exact d.top_le_gtChart_iff (0, F z) x j
    have ho : {z | ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφ D₀ ℂ (ex z).b (d.eX x)) j} ∈ nhds (0 : Fin g → ℂ) := by
      simp only [hS]
      refine Filter.eventually_all.2 fun k => ?_
      refine ((d.u.hol (D₀.P.L.U (j k)) 0).1.preimage
        (f := fun z => ![d.A.ct x + F z, d.A.ct x, F z, 0] k) ?_).mem_nhds (hj k)
      have := hFd.continuous
      fin_cases k <;> simp <;> fun_prop
    have h₂ := (d.hol_chi (d.eX x) j).comp (f := fun z => ((0, F z) : d.A.V))
      (s := {z | ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφ D₀ ℂ (ex z).b (d.eX x)) j})
      ((differentiable_const _).prodMk hFd).differentiableOn (fun z hz => by
        rw [Set.mem_setOf_eq, hb]; exact hz)
    have c₀ : ∀ z, ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφ D₀ ℂ (ex z).b (d.eX x)) j → ∀ l',
        chiVal (d.ex₀ (l', F z)) (d.eX x) j =
          eTwoPi (l' x) * frameProd d.u j ![d.A.ct x + F z, d.A.ct x, F z, 0] Out.DegPre.gtε := fun z hz l' =>
      d.chi_val (l', F z) x j (by rw [hb]; exact hz)
    have n₀ : ∀ z, ⊤ ≤ LB.wchart D₀.P.L (Out.DegPre.gtφ D₀ ℂ (ex z).b (d.eX x)) j →
        chiVal (d.ex₀ (0, F z)) (d.eX x) j ≠ 0 := fun z hz => by
      rw [c₀ z hz]
      exact mul_ne_zero (AnArc.e_ne_zero _) (frameProd_ne_zero d.u _ ((hS z).1 hz))
    refine (((hol_chi (d.eX x) j).mul (h₂.inv n₀)).congr fun z hz => ?_).differentiableAt ho
    refine eq_div_of_mul_eq (n₀ z hz) ?_
    have := c₀ z hz (l z)
    rw [hl] at this
    beta_reduce
    rw [this, Function.comp_apply, c₀ z hz]
    simp
  let L : d.A.X → (Fin g → ℂ) →L[ℂ] ℂ := fun x => fderiv ℂ (fun z => eTwoPi (l z x)) 0
  have hL : ∀ x z, eTwoPi (l z x) = Complex.exp (L x z) := fun x =>
    Doubling.eq_cexp_fderiv_of_map_add (hd x) (AnArc.e_ne_zero _) (hmul x)
  have hadd : ∀ x x' z, L (x + x') z = L x z + L x' z := fun x x' z => by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_smul_mem_countable
      (Set.countable_range fun n : ℤ => (n : ℂ) * (2 * Real.pi * Complex.I)) fun s => ?_
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (L (x + x') (s • z)) = Complex.exp (L x (s • z) + L x' (s • z)) by
        rw [Complex.exp_add, ← hL, ← hL, ← hL, map_add, AnArc.e_add])
    refine ⟨n, ?_⟩
    simp only [map_smul, smul_eq_mul] at hn ⊢
    linear_combination -hn
  let h₁ : (Fin g → ℂ) →ₗ[ℂ] (d.A.X →+ ℂ) :=
    { toFun := fun z => AddMonoidHom.mk' (fun x => (2 * Real.pi * Complex.I)⁻¹ * L x z) fun x x' => by
        rw [hadd, mul_add]
      map_add' := fun z z' => AddMonoidHom.ext fun x => by simp [mul_add]
      map_smul' := fun s z => AddMonoidHom.ext fun x => by simp [mul_left_comm s] }
  refine ⟨h₁.prod F, fun z => Eq.trans ((ex₀_eq_iff_char d _ _ _).2 fun x => ?_) (hl z)⟩
  rw [hL]
  exact congrArg Complex.exp (mul_inv_cancel_left₀ Complex.two_pi_I_ne_zero _)
end GlobalTheory.ArcCompare
