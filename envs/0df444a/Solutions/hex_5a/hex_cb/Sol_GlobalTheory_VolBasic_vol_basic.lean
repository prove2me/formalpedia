-- Prove2me | solution 1 for GlobalTheory.VolBasic.vol_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:54:49.159613+00:00
-- url     : https://prove2.me/submissions/5270f641-a3e8-456c-ba38-2dd87726cc1b

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_33.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsHaveFiniteDimensionInvarianceIsomorphismStatement
import Definitions.hex_5e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EventuallySectionAndRelAmplePowDivStatement
import Definitions.hex_cb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTheoremAndSectionsFiniteGrowthAbelianVariety
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_b6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionsGrowthBasicPropertiesAbelianVariety
import Theorems.hex_e5.hex_a3.Thm_GlobalTheory_VolBasic_tendsto_of_multiples
import Theorems.hex_74.hex_01.Thm_GlobalTheory_VolBasic_exists_h0Is
import Theorems.hex_22.hex_2b.Thm_GlobalTheory_VolBasic_Eff_nsmul
import Theorems.hex_2b.hex_f6.Thm_GlobalTheory_VolBasic_sectionsDim_congr_of_cechPicardClass_eq
import Theorems.hex_c4.hex_ff.Thm_GlobalTheory_VolBasic_h0_le
import Theorems.hex_d9.hex_15.Thm_GlobalTheory_VolBasic_cls_pow_pow
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_3d.hex_46.Thm_GlobalTheory_AbLaw_CubeAssembly_cube_and_sections
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b1.hex_04.Thm_GlobalTheory_CechPic_cls_div
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_26.Thm_GlobalTheory_T_eventually_section_and_relAmple_pow_div
import Theorems.hex_ac.hex_e3.Thm_GlobalTheory_T_sectionsHaveFiniteDimension_invariance_isomorphisms
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_51.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_div
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
open GlobalTheory GlobalTheory.VolBasic
open Filter Topology GlobalTheory.CechPic
variable {K : Type} [Field K] {X : Scheme.{0}}
namespace GlobalTheory.VolBasic
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (P : Out.PolAV (Sp K)) (M : LB P.A.left) (g : ℕ), M.IsLB → (∃ r, SectionsHaveFiniteDimension P.A.hom M r) ∧ (∀ δ δ', Vol P.A.hom M g δ → Vol P.A.hom M g δ' → δ = δ') ∧ (∀ (M' : LB P.A.left) δ, M'.IsLB → LBIso M M' → Vol P.A.hom M g δ → Vol P.A.hom M' g δ) ∧ (∀ (a : ℕ) δ, 1 ≤ a → Vol P.A.hom M g δ → Vol P.A.hom (lbPow M a) g ((a : ℝ) ^ g * δ)) ∧ (∀ (a : ℕ) δ, 1 ≤ a → Out.RelAmple P.A M → Vol P.A.hom (lbPow M a) g ((a : ℝ) ^ g * δ) → Vol P.A.hom M g δ) ∧ ∀ (M' : LB P.A.left) (s : (LB.div M' M).Sec), M'.IsLB → (∃ j, s.f j ≠ 0) → (∀ r r', SectionsHaveFiniteDimension P.A.hom M r → SectionsHaveFiniteDimension P.A.hom M' r' → r ≤ r') ∧ ∀ δ δ', Vol P.A.hom M g δ → Vol P.A.hom M' g δ' → δ ≤ δ' := by
  intro K _ _ P M g hM
  have := polAV_isIntegral_of_isAlgClosed K P
  have fin : ∀ N : LB P.A.left, N.IsLB → ∃ r, SectionsHaveFiniteDimension P.A.hom N r := fun N hN => by
    obtain ⟨n, hn⟩ := GlobalTheory.AbLaw.CubeAssembly.cube_and_sections.2.1 K P N hN
    refine exists_h0Is _ N ⟨n, fun s => ?_⟩
    obtain ⟨c, hc, hz⟩ := hn s
    refine ⟨fun k => (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom (c k), fun h => hc (funext fun k => ?_), fun j => ?_⟩
    · refine (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective ?_
      exact (congrFun h k).trans (map_zero _).symm
    · refine Eq.trans (Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_) (hz j)
      exact congrArg (P.A.hom.appLE ⊤ (N.U j) le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm_apply_apply (c k))
  have uniq : ∀ N : LB P.A.left, N.IsLB → ∀ r r', SectionsHaveFiniteDimension P.A.hom N r → SectionsHaveFiniteDimension P.A.hom N r' → r = r' :=
    fun N hN => (GlobalTheory.T.sectionsHaveFiniteDimension_invariance_isomorphisms K _ _ N hN).1
  refine ⟨fin M hM, ?_, ?_, ?_, ?_, ?_⟩
  · rintro δ δ' ⟨h, hh, ht⟩ ⟨h', hh', ht'⟩
    obtain rfl : h = h' := funext fun e => uniq _ (isLB_pow hM e) _ _ (hh e) (hh' e)
    exact tendsto_nhds_unique ht ht'
  · rintro M' δ hM' hi ⟨h, hh, ht⟩
    refine ⟨h, fun e => sectionsDim_congr_of_cechPicardClass_eq _ (isLB_pow hM e) (isLB_pow hM' e) ?_ (hh e), ht⟩
    rw [cls_lbPow hM, cls_lbPow hM', (cls_eq_iff hM hM').2 hi]
  · rintro a δ ha ⟨h, hh, ht⟩
    refine ⟨fun e => h (a * e), fun e => sectionsDim_congr_of_cechPicardClass_eq _ _ _ (cls_pow_pow hM a e).symm (hh _), ?_⟩
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hk : Tendsto (fun e : ℕ => a * e) atTop atTop :=
      tendsto_atTop_mono (fun e => Nat.le_mul_of_pos_left e ha) tendsto_id
    refine ((ht.comp hk).const_mul ((a : ℝ) ^ g)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with e he
    have he' : (0 : ℝ) < e := by exact_mod_cast he
    simp only [Function.comp_apply, Nat.cast_mul, mul_pow]
    field_simp
  · rintro a δ ha hamp ⟨h', hh', ht⟩
    choose h hh using fun e => fin _ (isLB_pow hM e)
    obtain rfl : h' = fun e => h (a * e) := funext fun e =>
      uniq _ (isLB_pow hM (a * e)) _ _ (sectionsDim_congr_of_cechPicardClass_eq _ _ _ (cls_pow_pow hM a e) (hh' e)) (hh _)
    obtain ⟨c, hc⟩ := eventually_atTop.1 (GlobalTheory.T.eventually_section_and_relAmple_pow_div K P M (lbPow M 0) hM (isLB_pow hM 0) hamp)
    refine ⟨h, hh, tendsto_of_multiples h a g c ha δ (fun e e' he => ?_) ht⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ e' by omega)
    refine h0_le _ (isLB_pow hM e) (isLB_pow hM (e + t))
      ⟨_, LB.isLB_div (isLB_pow hM t) (isLB_pow hM 0), ?_, (hc t (by omega)).1⟩ (hh _) (hh _)
    rw [cls_div (isLB_pow hM t) (isLB_pow hM 0), cls_lbPow hM, cls_lbPow hM, cls_lbPow hM, cls_lbPow hM,
      add_nsmul, zero_nsmul]
    abel
  · intro M' s hM' hs
    have he : Eff (cls M' hM' - cls M hM) := ⟨_, LB.isLB_div hM' hM, cls_div hM' hM _, s, hs⟩
    refine ⟨fun r r' => h0_le _ hM hM' he, ?_⟩
    rintro δ δ' ⟨h, hh, ht⟩ ⟨h', hh', ht'⟩
    refine le_of_tendsto_of_tendsto ht ht' ?_
    filter_upwards [eventually_gt_atTop 0] with e he0
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he0.ne'
    have : h (n + 1) ≤ h' (n + 1) := by
      refine h0_le _ (isLB_pow hM _) (isLB_pow hM' _) ?_ (hh _) (hh' _)
      rw [cls_lbPow hM, cls_lbPow hM', ← nsmul_sub]
      exact he.nsmul n
    exact div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity)
end GlobalTheory.VolBasic
