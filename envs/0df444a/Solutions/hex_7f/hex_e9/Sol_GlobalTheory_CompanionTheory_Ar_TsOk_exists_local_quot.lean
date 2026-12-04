-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsOk.exists_local_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:20:37.145637+00:00
-- url     : https://prove2.me/submissions/51fb52c2-6c34-4b7c-bdb8-1bd50dae6778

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
import Definitions.hex_63.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianHomLieExtends
import Definitions.hex_01.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianHomLieExtendsStatement
import Definitions.hex_a1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusEmbeddingLieInjectiveStatement
import Definitions.hex_91.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModelStatement
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_53.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianTorusLieSub
import Theorems.hex_4c.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_TsOk_lifts_cochar
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_c2.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_LieBaseChange_existsUnique_semilinear_lifts
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_LieHomOk_ext_of_spMap_injective
import Theorems.hex_66.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_LieHomOk_lifts_id
import Theorems.hex_02.hex_8e.Thm_GlobalTheory_CompanionTheory_Ar_LieHomOk_spMap_dualMap_comp
import Theorems.hex_07.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_lieModel_pullback
import Theorems.hex_15.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_dualMap_injective
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_61.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists_unique_diff
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_21.hex_87.Thm_GlobalTheory_Diag_isGrpPullback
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
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_40.hex_50.Thm_GlobalTheory_T_exists_cocharacter_lie_model
import Theorems.hex_97.hex_1f.Thm_GlobalTheory_T_torus_embedding_lie_injective
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_64.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_isGrpPullback
import Theorems.hex_11.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_ringHom_ext_ZU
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
open ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht (torusFst ringHom_ext_ZU)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TsOk
namespace GlobalTheory.CompanionTheory.Ar.TsOk
theorem _root_.solution {O T K : Type} [CommRing O] [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
    [Field K] [Algebra T K] [IsFractionRing T K] (a : O →+* T) (G : Over (Sp O)) [GrpObj G]
    (GK : Over (Sp K)) [GrpObj GK] (φ : GK.left ⟶ G.left) (hG : IsSemiAbelian G)
    (h : IsGrpPullback GK G (spMap ((algebraMap T K).comp a)) φ)
    (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (i : splitTorus (Sp K) X ⟶ GK) [IsMonHom i] [Mono i]
    (MT : LieModel (splitTorus (Sp K) X) (𝟙 _) (X →+ K)) (hMT : IsCocharLie MT)
    {E : Type} [AddCommGroup E] [Module O E] (M : LieModel G (𝟙 _) E)
    (e : E) (δ : X →+ O)
    (he : M.Lifts ((algebraMap T K).comp a) φ e
      (MT.pt (((algebraMap T K).comp a).toAddMonoidHom.comp δ) ≫ i))
    (a₀ : O) (ha₀ : a a₀ ≠ 0) (y : E) (hy : a₀ • y = e) :
    ∃ δT : X →+ T, ∀ χ, a a₀ * δT χ = a (δ χ) := by
  have := hG.comm
  have := hG.separated
  let y₀ : Sp T ⟶ Sp O := spMap a
  let g : Sp K ⟶ Sp T := spMap (algebraMap T K)
  have hgy : g ≫ y₀ = spMap ((algebraMap T K).comp a) := by
    simp only [g, y₀, spMap, CommRingCat.ofHom_comp, Spec.map_comp]
  let H := (Over.pullback y₀).obj G
  have hH : IsGrpPullback H G y₀ (pullback.fst G.hom y₀) := isGrpPullback_pullback G y₀
  have hHs : IsSemiAbelian H := IsSemiAbelian.pullback y₀ G hG
  have := hHs.comm
  have := hHs.smooth
  have := hHs.separated
  have hA := ((isGrpPullback_pullback H g).comp hH).congr hgy rfl
  obtain ⟨α, hαm, hα⟩ := grpPullback_iso h hA
  let TT := splitTorus (Sp T) X
  have hTb := GlobalTheory.Diag.isGrpPullback X g
  let β := GlobalTheory.Diag.baseChangeIso g X
  obtain ⟨F, ⟨hFm, hF⟩, -⟩ := GlobalTheory.existsUnique_hom_extension_semiAbelian T K TT H
    (GlobalTheory.Diag.isSemiAbelian _ X) hHs (β.hom ≫ i ≫ α.hom) inferInstance
  let φT : (splitTorus (Sp K) X).left ⟶ TT.left := β.inv.left ≫ pullback.fst TT.hom g
  let φH : GK.left ⟶ H.left := α.hom.left ≫ pullback.fst H.hom g
  have hφH : φH ≫ pullback.fst G.hom y₀ = φ := by
    simpa only [φH, Category.assoc] using hα
  have hGH : IsGrpPullback GK H g φH :=
    ((isGrpPullback_of_iso α).comp (isGrpPullback_pullback H g)).congr (Category.id_comp _) rfl
  have hC : φT ≫ F.left = i.left ≫ φH := by
    have hpull : ((Over.pullback g).map F).left ≫ pullback.fst H.hom g = pullback.fst TT.hom g ≫ F.left :=
      pullback.lift_fst _ _ _
    have hl : ((Over.pullback g).map F).left = β.hom.left ≫ i.left ≫ α.hom.left := by
      rw [hF]; rfl
    have hb : β.inv.left ≫ β.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, β.inv_hom_id, Over.id_left]
    simp only [φT, φH, Category.assoc]
    rw [← hpull, hl]
    simp only [Category.assoc]
    rw [reassoc_of% hb]
  have hgen : ∀ (A : Type) [CommRing A] (g' : K →+* A)
      (t : Over.mk (spMap g' ≫ spMap (algebraMap T K) ≫ 𝟙 (Sp T)) ⟶ TT), t ≫ F = 1 → t = 1 := by
    intro A _ g' t ht
    let W : Over (Sp K) := Over.mk (spMap g')
    have hg : W.hom ≫ g = spMap g' ≫ spMap (algebraMap T K) ≫ 𝟙 (Sp T) := by
      simp [W, g]
    let P₁ := LiePull.pts hTb hg
    let P₂ := LiePull.pts hGH hg
    have h₀ : P₁ (P₁.symm t) = t := P₁.apply_symm_apply t
    have h₁ : P₂ (P₁.symm t ≫ i) = t ≫ F := by
      apply Over.OverMorphism.ext
      have e₁ : (P₁.symm t).left ≫ φT = t.left := congrArg (fun z => z.left) h₀
      show ((P₁.symm t).left ≫ i.left) ≫ φH = t.left ≫ F.left
      rw [Category.assoc, ← hC, ← Category.assoc, e₁]
    have h₂ : P₁.symm t ≫ i = 1 := P₂.injective (by rw [h₁, ht, map_one])
    have h₃ : P₁.symm t = 1 := (cancel_mono i).1 (by rw [h₂, MonObj.one_comp])
    rw [← h₀, h₃, map_one]
  obtain ⟨ET, t1, t2, ⟨L⟩⟩ := lieModel_exists (Sp O) G T (spMap a ≫ 𝟙 _)
  have gen : ∀ (z : Sp T ⟶ Sp O), spMap a ≫ 𝟙 (Sp O) = z →
      ∃ N' : LieModel G z ET, ∀ x, (N'.pt x).left = (L.pt x).left := by
    rintro z rfl
    exact ⟨L, fun _ => rfl⟩
  obtain ⟨L', hL'⟩ := gen (𝟙 (Sp T) ≫ y₀) (by simp [y₀])
  obtain ⟨MH, hMH⟩ := (LiePull.lieModel_pullback _ _ G H y₀ _ hH T (𝟙 _) ET).1 L'
  obtain ⟨jT, hjT, -⟩ := LieBaseChange.existsUnique_semilinear_lifts (Sp O) G O T a (𝟙 _) E ET M L
  obtain ⟨MTT, hMTT⟩ := GlobalTheory.T.exists_cocharacter_lie_model (Sp T) X T (𝟙 _)
  obtain ⟨A, hAd, -⟩ := lieModel_exists_unique_diff (Sp T) TT H T (𝟙 _) (X →+ T) ET MTT MH F
  obtain ⟨hinj, hsat⟩ := GlobalTheory.T.torus_embedding_lie_injective T K (Sp T) (𝟙 _) H X F hgen MTT hMTT ET MH A hAd
  let δa : X →+ T := a.toAddMonoidHom.comp δ
  let v := MT.pt (((algebraMap T K).comp a).toAddMonoidHom.comp δ)
  have e₁ : v.left ≫ φT = spMap (dualMap (algebraMap T K)) ≫ (MTT.pt δa).left :=
    lifts_cochar g (algebraMap T K) (𝟙 _) (𝟙 _) (by simp [g]) MTT hMTT MT hMT δa
  have hright : spMap (dualMap (algebraMap T K)) ≫ (MTT.pt δa ≫ F).left ≫ pullback.fst G.hom y₀ =
      (v ≫ i).left ≫ φ := by
    rw [Over.comp_left, Category.assoc, ← Category.assoc (spMap _), ← e₁, Over.comp_left]
    simp only [Category.assoc]
    rw [reassoc_of% hC, hφH]
  have hleft : spMap (dualMap (algebraMap T K)) ≫ (MH.pt (jT e)).left ≫ pullback.fst G.hom y₀ =
      (v ≫ i).left ≫ φ := by
    rw [hMH, hL', LieHomOk.lifts_id _ _ _ _ (hjT e), ← Category.assoc,
      ← LieHomOk.spMap_dualMap_comp]
    exact he.symm
  have hw : ∀ q : epsAt (𝟙 (Sp T)) ⟶ H,
      (q.left ≫ pullback.fst G.hom y₀) ≫ G.hom = (epsAt (𝟙 (Sp T))).hom ≫ y₀ := fun q => by
    rw [Category.assoc, hH.1.w, ← Category.assoc, Over.w]
  have key : jT e = A δa := by
    apply MH.inj
    rw [hAd]
    apply Over.OverMorphism.ext
    apply hH.1.hom_ext
    · exact LieHomOk.ext_of_spMap_injective (dualMap (algebraMap T K))
        (LieTangent.dualMap_injective (IsFractionRing.injective T K)) G.hom _ _
        ((hw _).trans (hw _).symm) (hleft.trans hright.symm)
    · exact (Over.w _).trans (Over.w _).symm
  have hz : a a₀ • jT y = A δa := by
    rw [← key, ← hy, map_smulₛₗ]
  obtain ⟨δT, hδT⟩ := hsat (a a₀) (jT y) ha₀ (hz ▸ ⟨δa, rfl⟩)
  refine ⟨δT, fun χ => ?_⟩
  have e₃ : a a₀ • δT = δa := hinj (by rw [map_smul, hδT, hz])
  exact DFunLike.congr_fun e₃ χ
end GlobalTheory.CompanionTheory.Ar.TsOk
