-- Prove2me | solution 1 for PositivityTheory.Xgn.DegreeMultiplicationNorm.finrank_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:57:22.333245+00:00
-- url     : https://prove2.me/submissions/421b417e-b9b3-4f09-8c90-e86748de9e6e

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_5e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHighTwistSectionNeZeroStatement
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_95.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPositiveDefiniteQuadraticFormEndomorphisms
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_e0.hex_d2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_DegreeMultiplicationNorm
import Theorems.hex_f2.hex_23.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_quad_nat
import Theorems.hex_8a.hex_d8.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_quad_bound
import Theorems.hex_84.hex_a3.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_pow_eq_norm
import Theorems.hex_67.hex_d9.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_sandwich
import Theorems.hex_f5.hex_76.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_cls_pw
import Theorems.hex_78.hex_15.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_Eff_add
import Theorems.hex_2e.hex_51.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_eff_zero
import Theorems.hex_47.hex_00.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_eff_pull
import Theorems.hex_cd.hex_94.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_exists_eff_sub
import Theorems.hex_b4.hex_08.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_finrank_comp
import Theorems.hex_e5.hex_8c.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_finrank_le
import Theorems.hex_a9.hex_9b.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_pull_one
import Theorems.hex_8b.hex_10.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_pull_par
import Theorems.hex_8a.hex_76.Thm_PositivityTheory_Xgn_DegreeMultiplicationNorm_finrank_const
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_92.hex_ae.Thm_GlobalTheory_AbLaw_CubeProj_exists_gen_theta_abelianVariety
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_b6.hex_0d.Thm_GlobalTheory_SymVeryAmple_exists_symmetric_veryAmpleBy
import Theorems.hex_0f.hex_2e.Thm_GlobalTheory_T_isFinite_of_pull_veryAmple_iso_pow
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_T_isProjectiveOverRingByCharts_abelian_variety
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_4f.hex_af.Thm_GlobalTheory_UU_TorsionCount_nonempty_secEquiv
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_79.hex_c7.Thm_GlobalTheory_UU_degree_eq_pow_of_growth
import Theorems.hex_93.hex_e9.Thm_GlobalTheory_VeryAmpleGrowth_finite_monotone_growth
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_08.hex_44.Thm_GlobalTheory_flat_and_surjective_of_isFinite_grpEnd
import Theorems.hex_fa.hex_9e.Thm_GlobalTheory_forall_geometricallyIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.DegreeMultiplicationNorm
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU
open GlobalTheory.FiniteCover GlobalTheory.CechPic
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X : Scheme.{0}}
variable {k : Type} [Field k] [IsAlgClosed k] (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsCommMonObj B]
open NumberField
namespace PositivityTheory.Xgn.DegreeMultiplicationNorm
theorem _root_.solution {E : Type} [Field E] [NumberField E] (hB : IsAbelianScheme B) {g : ℕ}
    (hg : SmoothOfRelativeDimension g B.hom) (ρ : OAct (𝓞 E) B) (a : 𝓞 E) (ha : a ≠ 0) :
    ∃ (_ : IsFinite (ρ.act a).left) (_ : Flat (ρ.act a).left), ∀ x,
      (ρ.act a).left.finrank x ^ Module.finrank ℚ E = (Algebra.norm ℤ a).natAbs ^ (2 * g) := by
  have hG := GlobalTheory.globalFns_holds
  haveI := hB.smooth
  haveI := hB.proper
  haveI : GeometricallyIntegral B.hom :=
    GlobalTheory.forall_geometricallyIntegral_of_smooth_of_geometricallyConnected _ _ _ hB.smooth hB.geomConnected
  haveI : IsIntegral B.left := GeometricallyIntegral.isIntegral_of_subsingleton B.hom
  have hproj := GlobalTheory.T.isProjectiveOverRingByCharts_abelian_variety k B hB
  obtain ⟨H, m, s, hH, hs, hsym⟩ := GlobalTheory.SymVeryAmple.exists_symmetric_veryAmpleBy k B hB hproj
  have hΘ := GlobalTheory.AbLaw.CubeProj.exists_gen_theta_abelianVariety hG k B hB hproj H hH
  let q : 𝓞 E → Pic B.left := fun a => pull (ρ.act a).left (cls H hH)
  have a0 : ρ.act 0 = 1 := by
    have := ρ.add 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this.symm
  have h0 : q 0 = 0 := by simp only [q, a0, pull_one]
  have h1 : q 1 = cls H hH := by simp only [q, ρ.one, Over.id_left, pull_id]
  have hq : ∀ a b, q (a + b) + q (a - b) = 2 • q a + 2 • q b := fun a b => by
    have e : ρ.act (a - b) = ρ.act a * (ρ.act b)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← ρ.add, sub_add_cancel]
    simp only [q, ρ.add, e]
    exact pull_par B hH hΘ hsym _ _
  have hw : ∀ a, (ρ.act a).left ≫ B.hom = B.hom := fun a => Over.w _
  have hiso : ∀ n : ℕ, LBIso (AbLaw.pw H ((n ^ 2 : ℕ) : ℤ)) (H.pull (ρ.act n).left) := fun n => by
    refine (cls_eq_iff (isLB_pw hH _) (pull_isLB hH _)).1 ?_
    have e := quad_nat q h0 hq 1 n
    rw [nsmul_one, h1] at e
    rw [cls_pw hH, natCast_zsmul, ← e]
    rfl
  have hfin : ∀ a, a ≠ 0 → IsFinite (ρ.act a).left := fun a ha => by
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
    have hN : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact ha
    have h := GlobalTheory.T.isFinite_of_pull_veryAmple_iso_pow k _ _ B.hom _ H H m s _ hH hH inferInstance (by rw [hw]; exact hs)
      (Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 hN)) (hiso _)
    rw [← hb, mul_comm, ρ.mul, Over.comp_left] at h
    haveI : IsSeparated ((ρ.act b).left ≫ B.hom) := by rw [hw]; infer_instance
    haveI : IsSeparated (ρ.act b).left := IsSeparated.of_comp _ B.hom
    exact IsFinite.of_comp _ (ρ.act b).left
  have hfs : ∀ a, a ≠ 0 → Flat (ρ.act a).left ∧ Surjective (ρ.act a).left := fun a ha =>
    haveI := hfin a ha
    haveI := ρ.hom a
    GlobalTheory.flat_and_surjective_of_isFinite_grpEnd k B _
  let deg : 𝓞 E → ℕ := fun a => (ρ.act a).left.finrank (genericPoint B.left)
  have hd : ∀ a, a ≠ 0 → ∀ x, (ρ.act a).left.finrank x = deg a := fun a ha x =>
    haveI := hfin a ha
    haveI := (hfs a ha).1
    finrank_const B hB _ _ _
  obtain ⟨C₁, hC₁⟩ := finrank_le B.hom hg hH hs
  let S : AddSubmonoid (Pic B.left) := ⟨⟨{c | Eff c}, Eff.add⟩, eff_zero⟩
  have hS : ∀ a, q a ∈ S := fun a => eff_pull _ hH s hs.1
  obtain ⟨C₂, hC₂, hb⟩ := quad_bound q h0 hq S _ (h1 ▸ hS 1) hS (fun a => exists_eff_sub B.hom hH hs _)
    (RingOfIntegers.basis E) Finset.univ
  refine ⟨hfin a ha, (hfs a ha).1, fun x => ?_⟩
  rw [hd a ha]
  refine pow_eq_norm deg (2 * g) (C₁ * C₂ ^ g) (fun a b ha hb => ?_) (fun a ha => ?_) (fun n hn => ?_)
    (fun T c hc hx => ?_) a ha
  · haveI := hfin a ha
    haveI := hfin b hb
    obtain ⟨_, _⟩ := hfs a ha
    obtain ⟨_, _⟩ := hfs b hb
    refine finrank_comp (ρ.act a).left (ρ.act b).left (hd b hb) (hd a ha) fun x => ?_
    rw [← Over.comp_left, ← ρ.mul]
    exact hd _ (mul_ne_zero ha hb) x
  · haveI := hfin a ha
    obtain ⟨_, _⟩ := hfs a ha
    exact (ρ.act a).left.one_le_finrank_iff_surjective.2 inferInstance _
  · have hn' : (n : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hn
    haveI := hfin _ hn'
    obtain ⟨_, _⟩ := hfs _ hn'
    obtain ⟨hfin, hmono, c, C, hc1, hgrow⟩ :=
      GlobalTheory.VeryAmpleGrowth.finite_monotone_growth k B.left B.hom g hg H m s hH hs
    have e := TorsionCount.nonempty_secEquiv B.hom _ (hw n) hH (n ^ 2) (hiso n)
    obtain ⟨a, ha⟩ := sandwich k B.left B.left B.hom (ρ.act n).left H m s hH hs _ (hd _ hn') hfin fun t => by
      obtain ⟨e⟩ := e t
      haveI := hfin (n ^ 2 * t)
      exact Module.Finite.equiv e
    rw [pow_mul]
    refine GlobalTheory.UU.degree_eq_pow_of_growth (fun t : ℕ => Module.finrank k (SecOnR B.hom (AbLaw.pw H t) ⊤)) g c C a _
      (n ^ 2) hc1 (Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 hn)) hmono hgrow fun t => ?_
    obtain ⟨e₁⟩ := e (t + a)
    obtain ⟨e₂⟩ := e t
    exact ⟨(ha t).1.trans e₁.finrank_eq.ge, e₂.finrank_eq.le.trans (ha t).2⟩
  · haveI := hfin _ hx
    obtain ⟨_, _⟩ := hfs _ hx
    have hT : 1 ≤ T := by
      by_contra hT
      refine hx (Finset.sum_eq_zero fun i _ => ?_)
      have := hc i
      rw [show c i = 0 by omega, zero_smul]
    have := hC₁ _ (hw _) _ (hd _ hx) (C₂ * T ^ 2) (Nat.mul_pos hC₂ (pow_pos hT 2)) (hb T c hc)
    rwa [mul_pow, ← pow_mul, ← _root_.mul_assoc] at this
end PositivityTheory.Xgn.DegreeMultiplicationNorm
