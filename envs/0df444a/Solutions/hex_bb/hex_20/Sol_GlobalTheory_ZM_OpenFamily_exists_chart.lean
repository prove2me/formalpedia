-- Prove2me | solution 1 for GlobalTheory.ZM.OpenFamily.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:05:05.580602+00:00
-- url     : https://prove2.me/submissions/496933a3-0c13-4d5b-9b42-4d33daede40e

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_f1.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectNearGoodPrimeStatement
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChartStatement
import Definitions.hex_60.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyThetaCoordinateSchemeDataStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_5e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancel
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointsVanishingIdealRadicalHomogeneous
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCoverStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_40.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyThetaFamilyOverOpenClosure
import Theorems.hex_b0.hex_5f.Thm_GlobalTheory_ZM_OpenFamily_tmap_cast_left
import Theorems.hex_38.hex_49.Thm_GlobalTheory_ZM_OpenFamily_tmap_cast_right
import Theorems.hex_04.hex_a4.Thm_GlobalTheory_ZM_OpenFamily_shape_cast
import Theorems.hex_b3.hex_91.Thm_GlobalTheory_ZM_OpenFamily_hasTh_cast
import Theorems.hex_29.hex_85.Thm_GlobalTheory_ZM_OpenFamily_exists_spMap
import Theorems.hex_36.hex_30.Thm_GlobalTheory_ZM_OpenFamily_exists_fac_field
import Theorems.hex_70.hex_c3.Thm_GlobalTheory_ZM_OpenFamily_isReduced_of_open
import Theorems.hex_fd.hex_78.Thm_GlobalTheory_ZM_OpenFamily_isNoetherianRing_of_open
import Theorems.hex_c4.hex_1c.Thm_GlobalTheory_ZM_OpenFamily_secCoord_bc
import Theorems.hex_a0.hex_e9.Thm_GlobalTheory_ZM_OpenFamily_hasTh_of_secCoord
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_2a.hex_a9.Thm_GlobalTheory_CoverGlue_exists_fac_field
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_HasQExpansion_eq_zero
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_66.hex_b5.Thm_GlobalTheory_T_sectionCoordinateVector_exists_locally
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_04.hex_31.Thm_GlobalTheory_ZM_CoordChart_exists_spMap
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_ZM_DenseFib_exists_spMap
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_67.hex_af.Thm_GlobalTheory_ZM_RepMap_exists_spMap
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.OpenFamily
open GlobalTheory.ThetaClosed
variable {o : Type} [CommRing o] {g N' n : ℕ} {J : Type} {b : TBase o (N' ^ 2)} {em : o →+* ℂ}
  {C : TObj g (N' ^ 2) J b (spMap em) → Prop}
variable {I : Ideal (MvPolynomial (Ix g (N' ^ 2)) o)} {Y : MMPre n N' I}
  {Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {κ : ℕ}
namespace GlobalTheory.ZM.OpenFamily
theorem _root_.solution [IsNoetherianRing o] (hG : GenericObj C Y Mat κ)
    (hB : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] (β : o →+* R) (v : Ix g (N' ^ 2) → R),
      DenseP (objPrimes b Mat κ β v) → ∀ q₀ ∈ objPrimes b Mat κ β v,
      ∃ (f : R) (t : TObj g (N' ^ 2) J b (spMap ((algebraMap R (Localization.Away f)).comp β))), f ∉ q₀ ∧
        t.HasTh (𝟙 _) (fun a => (algebraMap R (Localization.Away f)) (v a)) ∧
        ∀ (K : Type) [Field K] [IsAlgClosed K] (x : (Localization.Away f) →+* K)
          (t' : TObj g (N' ^ 2) J b (spMap x ≫ spMap ((algebraMap R (Localization.Away f)).comp β))),
          t'.Shape Mat κ → t'.HasTh (𝟙 _) (fun a => x ((algebraMap R (Localization.Away f)) (v a))) →
          TMap t' t (spMap x))
    (K : Type) [Field K] [IsAlgClosed K] (z : Sp K ⟶ Y.MM) (t' : TObj g (N' ^ 2) J b (z ≫ Y.s))
    (v' : Ix g (N' ^ 2) → K) (hsh : t'.Shape Mat κ) (hth : t'.HasTh (𝟙 _) v') (hv' : SecCoord Y.de Y.th z v')
    (p : Sp K) : ∃ (R : Type) (_ : CommRing R) (x : Sp R ⟶ Y.MM) (v : Ix g (N' ^ 2) → R)
      (t : TObj g (N' ^ 2) J b (x ≫ Y.s)), IsChart Y Mat κ x v t ∧ z p ∈ Set.range x := by
  obtain ⟨R0, _, x0, v0, hx0, hp0, hsc0⟩ := (GlobalTheory.T.sectionCoordinateVector_exists_locally Y.MM Y.de _ Y.th Y.isLB).2.2 (z p)
  haveI : IsOpenImmersion x0 := hx0
  haveI : IsReduced Y.MM := Y.reduced
  haveI : _root_.IsReduced R0 := isReduced_of_open x0
  haveI : IsNoetherianRing R0 := isNoetherianRing_of_open Y.qproj x0
  obtain ⟨β, hβ⟩ := exists_spMap (x0 ≫ Y.s)
  obtain ⟨y0, hy0⟩ := exists_fac_field x0 z p hp0
  have hD : DenseP (objPrimes b Mat κ β v0) := by
    intro f hf
    have hmem : f ∈ (⊥ : Ideal R0).radical := by
      rw [← Ideal.sInf_minimalPrimes]
      refine Submodule.mem_sInf.2 (fun q hq => ?_)
      obtain ⟨K, _, _, y, t, hker, hsh, hth, -⟩ := hG R0 x0 v0 hx0 hsc0 q hq
      have hb : spMap y ≫ x0 ≫ Y.s = spMap y ≫ spMap β := by rw [hβ]
      exact hf q ⟨K, inferInstance, inferInstance, y, cast t hb, hker, by rw [shape_cast]; exact hsh,
        by rw [hasTh_cast]; exact hth⟩ hq.1.1
    obtain ⟨n, hn⟩ := hmem
    exact IsReduced.eq_zero f ⟨n, Ideal.mem_bot.1 hn⟩
  have hq0 : RingHom.ker y0 ∈ objPrimes b Mat κ β v0 := by
    have hb : z ≫ Y.s = spMap y0 ≫ spMap β := by rw [← hy0, Category.assoc, hβ]
    have hsc1 : SecCoord Y.de Y.th z (fun a => y0 (v0 a)) := by
      rw [← hy0]; exact secCoord_bc hsc0 y0
    refine ⟨K, inferInstance, inferInstance, y0, cast t' hb, rfl, by rw [shape_cast]; exact hsh, ?_⟩
    rw [hasTh_cast]
    exact hasTh_of_secCoord hv' hsc1 hth
  obtain ⟨f, t, hf, hth0, huniv⟩ := hB R0 β v0 hD _ hq0
  have hbt : spMap ((algebraMap R0 (Localization.Away f)).comp β) =
      (spMap (algebraMap R0 (Localization.Away f)) ≫ x0) ≫ Y.s := by
    rw [Category.assoc, hβ, GlobalTheory.ThetaClosed.spMap_comp']
  haveI : IsOpenImmersion (spMap (algebraMap R0 (Localization.Away f))) := by
    first
    | infer_instance
    | (unfold spMap; infer_instance)
  refine ⟨Localization.Away f, inferInstance, spMap (algebraMap R0 (Localization.Away f)) ≫ x0,
    fun a => algebraMap R0 (Localization.Away f) (v0 a), cast t hbt, ?_, ?_⟩
  · unfold IsChart
    refine ⟨inferInstance, secCoord_bc hsc0 _, by rw [hasTh_cast]; exact hth0, ?_⟩
    intro K' _ _ y s' t'' v'' hs' hsh'' hth'' hsc''
    obtain ⟨y', rfl⟩ := exists_spMap y
    have hb2 : s' = spMap y' ≫ spMap ((algebraMap R0 (Localization.Away f)).comp β) := by rw [hs', ← hbt]
    have hsc2 := secCoord_bc (secCoord_bc hsc0 (algebraMap R0 (Localization.Away f))) y'
    have hth2 : t''.HasTh (𝟙 _) (fun a => y' (algebraMap R0 (Localization.Away f) (v0 a))) :=
      hasTh_of_secCoord hsc'' hsc2 hth''
    have key := huniv K' y' (cast t'' hb2) (by rw [shape_cast]; exact hsh'') (by rw [hasTh_cast]; exact hth2)
    rw [tmap_cast_left] at key
    rw [tmap_cast_right]; exact key
  · have h1 : (spMap y0 p) ∈ Set.range (spMap (algebraMap R0 (Localization.Away f))) := by
      change (show PrimeSpectrum R0 from spMap y0 p) ∈
        Set.range (PrimeSpectrum.comap (algebraMap R0 (Localization.Away f)))
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away f) f]
      change f ∉ Ideal.comap y0 (show PrimeSpectrum K from p).asIdeal
      rw [Ideal.eq_bot_of_prime (show PrimeSpectrum K from p).asIdeal, ← RingHom.ker_eq_comap_bot]
      exact hf
    obtain ⟨r, hr⟩ := h1
    refine ⟨r, ?_⟩
    rw [← hy0]
    simp [hr]
end GlobalTheory.ZM.OpenFamily
