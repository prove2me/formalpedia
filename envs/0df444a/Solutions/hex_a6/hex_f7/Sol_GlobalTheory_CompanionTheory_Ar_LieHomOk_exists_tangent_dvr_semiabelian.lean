-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieHomOk.exists_tangent_dvr_semiabelian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:04:31.229533+00:00
-- url     : https://prove2.me/submissions/4d1ceb0f-4b3f-40bb-8e37-4264c7a70a63

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_3a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinear
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_ce.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFunctorialMap
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_65.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorExtendsDvrStatement
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_63.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianHomLieExtends
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_40.hex_f2.Thm_GlobalTheory_existsUnique_hom_extension_semiAbelian
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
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



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieHomOk
namespace GlobalTheory.CompanionTheory.Ar.LieHomOk
theorem _root_.solution {O T K : Type} [CommRing O] [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
    [Field K] [Algebra T K] [IsFractionRing T K] (a : O →+* T) (G G' : Over (Sp O)) [GrpObj G] [GrpObj G']
    (GK GK' : Over (Sp K)) [GrpObj GK] [GrpObj GK'] (φ : GK.left ⟶ G.left) (φ' : GK'.left ⟶ G'.left)
    (hG : IsSemiAbelian G) (hG' : IsSemiAbelian G')
    (h : IsGrpPullback GK G (spMap ((algebraMap T K).comp a)) φ)
    (h' : IsGrpPullback GK' G' (spMap ((algebraMap T K).comp a)) φ') (q : GK ⟶ GK') [IsMonHom q]
    (x : Sp T ⟶ Sp O) (hx : x = 𝟙 (Sp T) ≫ spMap a)
    (t : epsAt x ⟶ G) (ht : IsTanAt G _ t) (v : epsAt (𝟙 (Sp K)) ⟶ GK)
    (hv : v.left ≫ φ = spMap (dualMap (algebraMap T K)) ≫ t.left) :
    ∃ w : epsAt x ⟶ G', IsTanAt G' _ w ∧
      (v ≫ q).left ≫ φ' = spMap (dualMap (algebraMap T K)) ≫ w.left := by
  subst hx
  let y : Sp T ⟶ Sp O := spMap a
  let g : Sp K ⟶ Sp T := spMap (algebraMap T K)
  have hgy : g ≫ y = spMap ((algebraMap T K).comp a) := by
    simp only [g, y, spMap, CommRingCat.ofHom_comp, Spec.map_comp]
  let H := (Over.pullback y).obj G
  let H' := (Over.pullback y).obj G'
  have hH : IsGrpPullback H G y (pullback.fst G.hom y) := isGrpPullback_pullback G y
  have hH' : IsGrpPullback H' G' y (pullback.fst G'.hom y) := isGrpPullback_pullback G' y
  have hA := ((isGrpPullback_pullback H g).comp hH).congr hgy rfl
  have hA' := ((isGrpPullback_pullback H' g).comp hH').congr hgy rfl
  obtain ⟨α, hαm, hα⟩ := grpPullback_iso hA h
  obtain ⟨β, hβm, hβ⟩ := grpPullback_iso h' hA'
  obtain ⟨F, ⟨hF, hF'⟩, -⟩ := GlobalTheory.existsUnique_hom_extension_semiAbelian T K H H'
    (IsSemiAbelian.pullback y G hG) (IsSemiAbelian.pullback y G' hG') (α.hom ≫ q ≫ β.hom) inferInstance
  let w₀ : epsAt (𝟙 (Sp T)) ⟶ H := (LiePull.tanPts hH (𝟙 _)).symm t
  have hw₀ : w₀.left ≫ pullback.fst G.hom y = t.left := by
    rw [← LiePull.pts_left hH (LiePull.eps_assoc _) w₀]
    exact congrArg (fun z => z.left) ((LiePull.tanPts hH (𝟙 _)).apply_symm_apply t)
  have hw₀t : IsTanAt H _ w₀ := (LiePull.isTan_iff hH _ w₀).1 (by
    rw [show LiePull.tanPts hH (𝟙 _) w₀ = t from (LiePull.tanPts hH (𝟙 _)).apply_symm_apply t]
    exact ht)
  have hw₁t : IsTanAt H' (𝟙 _) (w₀ ≫ F) := by
    unfold IsTanAt at hw₀t ⊢
    rw [Over.comp_left, ← Category.assoc, hw₀t, ← Over.comp_left, MonObj.one_comp]
  refine ⟨LiePull.tanPts hH' (𝟙 _) (w₀ ≫ F), (LiePull.isTan_iff hH' _ _).2 hw₁t, ?_⟩
  have hpull : ∀ {X Y : Over (Sp T)} (b : X ⟶ Y),
      ((Over.pullback g).map b).left ≫ pullback.fst Y.hom g = pullback.fst X.hom g ≫ b.left :=
    fun b => pullback.lift_fst _ _ _
  have hαi : α.inv.left ≫ pullback.fst H.hom g ≫ pullback.fst G.hom y = φ := by
    rw [← hα, ← Category.assoc, ← Over.comp_left, α.inv_hom_id, Over.id_left, Category.id_comp]
  have hz : v.left ≫ α.inv.left ≫ pullback.fst H.hom g =
      spMap (dualMap (algebraMap T K)) ≫ w₀.left := by
    apply pullback.hom_ext
    · simp only [Category.assoc]
      rw [hαi, hv, hw₀]
    · have c1 : pullback.fst H.hom g ≫ pullback.snd G.hom y = pullback.snd H.hom g ≫ g :=
        pullback.condition
      have c2 : α.inv.left ≫ pullback.snd H.hom g = GK.hom := Over.w α.inv
      have c3 : v.left ≫ GK.hom = (epsAt (𝟙 (Sp K))).hom := Over.w v
      have c4 : w₀.left ≫ pullback.snd G.hom y = (epsAt (𝟙 (Sp T))).hom := Over.w w₀
      simp only [Category.assoc]
      rw [c1, reassoc_of% c2, reassoc_of% c3, c4]
      have c5 := LieTangent.spec_dual_alg (algebraMap T K)
      show (Spec.map _ ≫ 𝟙 _) ≫ g = spMap _ ≫ Spec.map _ ≫ 𝟙 _
      rw [Category.comp_id, Category.comp_id]
      exact c5.symm
  have hq : q ≫ β.hom = α.inv ≫ (Over.pullback g).map F := by
    rw [hF', Iso.inv_hom_id_assoc]
  have hql : q.left ≫ β.hom.left = α.inv.left ≫ ((Over.pullback g).map F).left := by
    rw [← Over.comp_left, hq, Over.comp_left]
  show (v.left ≫ q.left) ≫ φ' = _ ≫ (w₀.left ≫ F.left) ≫ pullback.fst G'.hom y
  rw [← hβ]
  simp only [Category.assoc]
  rw [reassoc_of% hql, reassoc_of% (hpull F)]
  rw [← Category.assoc (spMap _), ← hz]
  simp only [Category.assoc]
end GlobalTheory.CompanionTheory.Ar.LieHomOk
