-- Prove2me | solution 1 for GlobalTheory.LevelRigid.serreFromPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:44:47.983171+00:00
-- url     : https://prove2.me/submissions/efdd7cfe-a971-4cfe-9357-5434be193408

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PairingIsoPullback
import Theorems.hex_aa.hex_bd.Thm_GlobalTheory_LevelRigid_exists_comparison
import Theorems.hex_a0.hex_ba.Thm_GlobalTheory_LevelRigid_ext_of_schDom
import Theorems.hex_97.hex_bc.Thm_GlobalTheory_LevelRigid_schDom_spec_map
import Theorems.hex_30.hex_5a.Thm_GlobalTheory_LevelRigid_fix_torsion
import Theorems.hex_1b.hex_81.Thm_GlobalTheory_LevelRigid_isoInv_isGen
import Theorems.hex_a7.hex_7d.Thm_GlobalTheory_LevelRigid_pullGenLB_isGen
import Theorems.hex_b2.hex_0e.Thm_GlobalTheory_LevelRigid_exists_gen_congr
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_8a.hex_3d.Thm_GlobalTheory_MatchRigid_fix_torsion
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_15.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_cancel
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_bf.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pgen_pullCongr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelRigid
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
set_option maxHeartbeats 6400000
namespace GlobalTheory.LevelRigid
theorem _root_.solution (hS : Out.SerreSt) (hMul : Out.MulNSt) (hBC : Out.PolBaseChangeSt) : SerreFromPoints := by
  intro E _ _ _ H D l c k _ bF a P _ oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ d₁ d₂ hpts
  letI := H.starRing
  obtain ⟨θ, wθ, -, hθ, hθφ, -, -, gθ, -, -⟩ := exists_comparison E H D l c k bF a P oP φ₁ φ₂ he₁ he₂ w₁ w₂ e₁ e₂ d₁ d₂
  have d₁' := d₁
  have d₂' := d₂
  unfold WitData at d₁' d₂'
  obtain ⟨s1, -⟩ := d₁'
  obtain ⟨s1', -⟩ := d₂'
  have : CharZero k := charZero_of_injective_ringHom bF.injective
  have : CharZero (PowerSeries k) := charZero_of_injective_ringHom (f := PowerSeries.C (R := k))
    (fun a b h => by simpa using congrArg (PowerSeries.constantCoeff (R := k)) h)
  have : CharZero (FractionRing (PowerSeries k)) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective (PowerSeries k) _)
  let F := AlgebraicClosure (FractionRing (PowerSeries k))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap (FractionRing (PowerSeries k)) F).injective
  let jFR : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of (PowerSeries k)) :=
    Out.jFK (R := PowerSeries k) F ≫ Out.jK (PowerSeries k)
  obtain ⟨P', g', hg, -, hmul, t, gt⟩ := hBC _ _ jFR P.toPre.P
  have gpA : IsGrpPullback P'.A P.toPre.P.A jFR g' := ⟨hg, fun T x y x₀ y₀ hx hy => by
    have e₁ : x₀ = Out.toBase hg.w x := Over.OverMorphism.ext hx
    have e₂ : y₀ = Out.toBase hg.w y := Over.OverMorphism.ext hy
    rw [e₁, e₂, ← hmul]; rfl⟩
  have mθ : IsMonHom θ.hom := hθ
  obtain ⟨θF, mθF, hθF⟩ := grpPullback_iso ((gpA.comp (isGrpPullback_of_iso θ)).congr (Category.comp_id _) rfl) gpA
  have hθF' : θF.hom.left ≫ g' = g' ≫ θ.hom.left := hθF
  have hM1 : 1 ≤ l.M := le_trans (by norm_num) l.three_le
  have hMF : (l.M : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let tb : (𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ P'.A) →*
      (Over.mk ((𝟙_ (Over (Spec (CommRingCat.of F)))).hom ≫ jFR) ⟶ P.toPre.P.A) :=
    MonoidHom.mk' (Out.toBase hg.w) (fun x y => hmul _ x y)
  let eT : Over.mk ((𝟙_ (Over (Spec (CommRingCat.of F)))).hom ≫ jFR) ≅ Out.TF (R := PowerSeries k) F :=
    Over.isoMk (Iso.refl _) (by simp [jFR, Out.TF])
  have hσ : ∀ x' : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ P'.A, x' ^ l.M = 1 → x' ≫ θF.hom = x' := by
    intro x' hx'
    let x : Out.TF (R := PowerSeries k) F ⟶ P.toPre.P.A := eT.inv ≫ tb x'
    have hx : x ^ l.M = 1 := by
      show (eT.inv ≫ tb x') ^ l.M = 1
      rw [← MonObj.comp_pow, ← map_pow, hx', map_one]
      simp
    have h1 := hpts F x hx
    have hxl : x.left = x'.left ≫ g' := by
      show (eT.inv ≫ Out.toBase hg.w x').left = _
      simp [eT, Out.toBase]
    rw [hxl] at h1
    have h2 : (x'.left ≫ g') ≫ θ.hom.left = x'.left ≫ g' := by
      apply s1'.1.hom_ext
      · rw [Category.assoc, hθφ]; exact h1
      · rw [Category.assoc, Over.w θ.hom]
    ext1
    apply hg.hom_ext
    · rw [Over.comp_left, Category.assoc, hθF', ← Category.assoc]; exact h2
    · rw [Over.comp_left, Category.assoc, Over.w θF.hom]
  have hgen : ∀ p : Spec (CommRingCat.of F), ∃ V : (Spec (CommRingCat.of F)).Opens, p ∈ V ∧
      ∃ c : LB.Gen ((LB.LinComb P'.L (K := Fin 2) ![θF.hom.left, 𝟙 P'.A.left] ![1, -1]).pull
        (P'.A.hom ⁻¹ᵁ V).ι), c.IsGen := by
    intro p
    have pu := (isGen_iff (isoInv t)).1 (isoInv_isGen gt)
    have pθ := (isGen_iff wθ).1 gθ
    obtain ⟨w₁c, T₁⟩ := exists_comp P.toPre.P.isLB wθ (isoInv t) pθ pu P.toPre.P.isLB P'.isLB
    have hc : g' ≫ θ.hom.left = θF.hom.left ≫ g' := hθF'.symm
    have pc := pgen_pullCongr hc (T₁.pgen_comp P.toPre.P.isLB pθ pu)
    obtain ⟨w', T₂⟩ := exists_cancel P.toPre.P.isLB (isoInv t) (pullCongr hc w₁c) pu pc P'.isLB P'.isLB
    have pw' := T₂.pgen_cancel P.toPre.P.isLB pu pc
    obtain ⟨c₁, gc₁⟩ := exists_gen_congr (Category.id_comp θF.hom.left) (gen_of_iso pw' (𝟙 _))
    exact ⟨⊤, trivial, pullGenLB c₁ _, pullGenLB_isGen gc₁ _⟩
  have hθ1 : θF.hom = 𝟙 P'.A := hS _ P' l.M l.three_le θF mθF hgen
    (fun T x hx => fix_torsion hMul P' l.M hM1 hMF θF.hom hσ T x hx)
  have hg1 : g' ≫ θ.hom.left = g' := by rw [← hθF', hθ1, Over.id_left, Category.id_comp]
  haveI : IsSchemeTheoreticallyDominant (Out.jK (PowerSeries k)) :=
    schDom_spec_map _ (IsFractionRing.injective (PowerSeries k) _)
  haveI : IsSchemeTheoreticallyDominant (Out.jFK (R := PowerSeries k) F) :=
    schDom_spec_map _ (algebraMap (FractionRing (PowerSeries k)) F).injective
  haveI : IsSchemeTheoreticallyDominant jFR := by show IsSchemeTheoreticallyDominant (_ ≫ _); infer_instance
  haveI : QuasiCompact jFR := by show QuasiCompact (_ ≫ _); infer_instance
  haveI := P.toPre.P.isAb.smooth
  haveI := a.D₀.P.isAb.proper
  haveI : IsSchemeTheoreticallyDominant g' := IsSchemeTheoreticallyDominant.of_isPullback hg.flip
  refine ext_of_schDom a.D₀.P.A.hom (s1.1.w.trans s1'.1.w.symm) g' ?_
  rw [← hθφ, ← Category.assoc, hg1]
end GlobalTheory.LevelRigid
