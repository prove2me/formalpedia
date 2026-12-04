-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TsOk.saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:18:49.44353+00:00
-- url     : https://prove2.me/submissions/63722fef-ad4a-4a0f-aa99-0de007940762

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
import Theorems.hex_ea.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_TsOk_dvd_of_forall_maximal
import Theorems.hex_93.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_TsOk_exists_quot_at
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_27.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_LieHomOk_exists_generic_model
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_LieHomOk_ext_of_spMap_injective
import Theorems.hex_66.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_LieHomOk_lifts_id
import Theorems.hex_15.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_dualMap_injective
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
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_40.hex_50.Thm_GlobalTheory_T_exists_cocharacter_lie_model
import Theorems.hex_fc.hex_ad.Thm_GlobalTheory_T_semiabelian_hom_lie_extends
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K] (G : Over (Sp O)) [GrpObj G] (GK : Over (Sp K)) [GrpObj GK] (φ : GK.left ⟶ G.left), IsSemiAbelian G → IsGrpPullback GK G (spMap (algebraMap O K)) φ → ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (i : splitTorus (Sp K) X ⟶ GK) [IsMonHom i] [Mono i] (MT : LieModel (splitTorus (Sp K) X) (𝟙 _) (X →+ K)), IsCocharLie MT → ∀ (E : Type) [AddCommGroup E] [Module O E] (M : LieModel G (𝟙 _) E), ∃ io : (X →+ O) →ₗ[O] E, (∀ δ, M.Lifts (algebraMap O K) φ (io δ) (MT.pt ((algebraMap O K).toAddMonoidHom.comp δ) ≫ i)) ∧ Function.Injective io ∧ ∀ (a : O) (y : E), a ≠ 0 → a • y ∈ LinearMap.range io → y ∈ LinearMap.range io := by
  intro O K _ _ _ _ _ G _ GK _ φ hG h X _ _ _ i _ _ MT hMT E _ _ M
  have := hG.comm
  have := hG.separated
  obtain ⟨MTO, hMTO⟩ := GlobalTheory.T.exists_cocharacter_lie_model (Sp O) X O (𝟙 _)
  have hT := GlobalTheory.Diag.isGrpPullback X (spMap (algebraMap O K))
  obtain ⟨io, hio⟩ := GlobalTheory.T.semiabelian_hom_lie_extends O K (splitTorus (Sp O) X) G (splitTorus (Sp K) X) GK _ φ
    (GlobalTheory.Diag.isSemiAbelian _ X) hG hT h i (X →+ O) E MTO M
  have hL : ∀ δ, M.Lifts (algebraMap O K) φ (io δ)
      (MT.pt ((algebraMap O K).toAddMonoidHom.comp δ) ≫ i) := fun δ =>
    hio δ _ (lifts_cochar (spMap (algebraMap O K)) (algebraMap O K) (𝟙 _) (𝟙 _) (by simp) MTO hMTO MT hMT δ)
  have hcinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hinj : Function.Injective io := by
    intro δ δ' e
    have e₁ : MT.pt ((algebraMap O K).toAddMonoidHom.comp δ) ≫ i =
        MT.pt ((algebraMap O K).toAddMonoidHom.comp δ') ≫ i := by
      apply Over.OverMorphism.ext
      apply h.1.hom_ext
      · have l₁ := hL δ
        have l₂ := hL δ'
        unfold LieModel.Lifts at l₁ l₂
        rw [l₁, l₂, e]
      · exact (Over.w _).trans (Over.w _).symm
    have e₂ := MT.inj ((cancel_mono i).1 e₁)
    ext χ
    exact hcinj (DFunLike.congr_fun e₂ χ)
  obtain ⟨EK, i1, i2, MK, N, j, -, hj⟩ := LieHomOk.exists_generic_model (algebraMap O K) G GK φ h M
  have hjj : ∀ a, spMap (dualMap (algebraMap O K)) ≫ (M.pt a).left = (N.pt (j a)).left :=
    fun a => (LieHomOk.lifts_id _ _ _ _ (hj a)).symm
  have hjinj : Function.Injective j := fun a b hab => M.inj (Over.OverMorphism.ext
    (LieHomOk.ext_of_spMap_injective (dualMap (algebraMap O K)) (LieTangent.dualMap_injective hcinj) G.hom _ _
      ((Over.w (M.pt a)).trans (Over.w (M.pt b)).symm) (by rw [hjj, hjj, hab])))
  have htf : ∀ (a : O) (z : E), a ≠ 0 → a • z = 0 → z = 0 := by
    intro a z ha hz
    have h₁ := congrArg j hz
    rw [map_smulₛₗ, map_zero] at h₁
    have h₂ : algebraMap O K a ≠ 0 := fun h0 => ha (hcinj (h0.trans (map_zero _).symm))
    exact hjinj ((smul_eq_zero.1 h₁).resolve_left h₂ |>.trans (map_zero j).symm)
  refine ⟨io, hL, hinj, fun a y ha hy => ?_⟩
  obtain ⟨δ, hδ⟩ := hy
  by_cases hO : IsField O
  · obtain ⟨b, hb⟩ := hO.mul_inv_cancel ha
    exact ⟨b • δ, by rw [map_smul, hδ, smul_smul, mul_comm, hb, one_smul]⟩
  · have hdiv : ∀ χ, ∃ r : O, δ χ = a * r := fun χ => dvd_of_forall_maximal a (δ χ) fun P hP =>
      exists_quot_at hO G GK φ hG h X i MT hMT M (io δ) δ (hL δ) a ha y hδ.symm P hP χ
    choose r hr using hdiv
    let δ' : X →+ O := AddMonoidHom.mk' r fun p q =>
      mul_left_cancel₀ ha (by rw [_root_.mul_add, ← hr, ← hr, ← hr, map_add])
    have e₁ : a • δ' = δ := by
      ext χ
      exact (hr χ).symm
    refine ⟨δ', sub_eq_zero.1 (htf a _ ha ?_)⟩
    rw [smul_sub, ← map_smul, e₁, hδ, sub_self]
end GlobalTheory.CompanionTheory.Ar.TsOk
