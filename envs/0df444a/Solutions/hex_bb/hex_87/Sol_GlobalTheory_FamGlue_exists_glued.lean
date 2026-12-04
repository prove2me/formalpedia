-- Prove2me | solution 1 for GlobalTheory.FamGlue.exists_glued
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:04:37.717316+00:00
-- url     : https://prove2.me/submissions/3ed8e143-cfe4-434e-84e6-e5b3c8b21f32

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_af.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullbackStatement
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_e8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyFromVeryDensePointsStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_b4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VeryDenseClosedPointObjectsOfMinimalPrimesStatement
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChartStatement
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapeOfGenericPointStatement
import Definitions.hex_5d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianSchemeStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCoverStatement
import Definitions.hex_00.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyOverThetaPointScheme
import Theorems.hex_ce.hex_2b.Thm_GlobalTheory_FamGlue_exists_spMap
import Theorems.hex_cc.hex_af.Thm_GlobalTheory_FamGlue_exists_geomPt
import Theorems.hex_62.hex_72.Thm_GlobalTheory_FamGlue_tpull
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_FamGlue_tcomp
import Theorems.hex_22.hex_c6.Thm_GlobalTheory_FamGlue_shape_pull
import Theorems.hex_bc.hex_72.Thm_GlobalTheory_FamGlue_shape_of_fibres
import Theorems.hex_f7.hex_e0.Thm_GlobalTheory_FamGlue_dense_fromSet
import Theorems.hex_2e.hex_cf.Thm_GlobalTheory_FamGlue_hasTh_iff
import Theorems.hex_ba.hex_c8.Thm_GlobalTheory_FamGlue_hasTh_pull
import Theorems.hex_0c.hex_a9.Thm_GlobalTheory_FamGlue_hasTh_iff_secCoord
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_96.hex_46.Thm_GlobalTheory_GenericObject_hasTh_unit_mul
import Theorems.hex_2b.hex_0f.Thm_GlobalTheory_GenericSpread_hasTh_unit_mul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_7d.hex_77.Thm_GlobalTheory_T_exists_thetaLevelAbelianScheme_glue_affineCover
import Theorems.hex_66.hex_b5.Thm_GlobalTheory_T_sectionCoordinateVector_exists_locally
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_T_thetaLevel_iso_unique_of_dense_common_fibres
import Theorems.hex_0d.hex_6d.Thm_GlobalTheory_ThetaClosed_hasTh_unit_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_31.Thm_GlobalTheory_ZM_CoordChart_exists_spMap
import Theorems.hex_4f.hex_f5.Thm_GlobalTheory_ZM_Coord_secCoord_bc_scale_unique
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_ZM_DenseFib_exists_spMap
import Theorems.hex_67.hex_af.Thm_GlobalTheory_ZM_RepMap_exists_spMap
import Theorems.hex_b4.hex_8a.Thm_GlobalTheory_ZM_SegreCoord_uniq
import Theorems.hex_f5.hex_07.Thm_GlobalTheory_ZM_ThIdeal_hasTh_unit_mul
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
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
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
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
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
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
open GlobalTheory GlobalTheory.FamGlue
open ShapePull ThetaClosed
variable {o : Type} [CommRing o] {g N' : ℕ} {J : Type} {b : TBase o (N' ^ 2)}
  {Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {κ : ℕ}
namespace GlobalTheory.FamGlue
theorem _root_.solution (h₁ : Out.Laws) (h₂ : Out.Laws2) (ho : Odd N') {m : ℕ} (hm : 2 ≤ m) (hm' : m ^ 2 ∣ N')
    {em : o →+* ℂ} {C : TObj g (N' ^ 2) J b (spMap em) → Prop} {X : Scheme.{0}} [IsReduced X] [IsLocallyNoetherian X]
    (s : X ⟶ Sp o) (M : LB X) (hM : M.IsLB) (th : Ix g (N' ^ 2) → M.Sec)
    (H : ∀ (R : Type) [CommRing R] (x : Sp R ⟶ X) (v : Ix g (N' ^ 2) → R), IsOpenImmersion x → SecCoord M th x v →
      ∃ t : TObj g (N' ^ 2) J b (x ≫ s), Dense (fromSet em C t) ∧ t.Shape Mat κ ∧ t.HasTh (𝟙 _) v ∧
        ∀ (K : Type) [Field K] [IsAlgClosed K] (z : R →+* K) (t' : TObj g (N' ^ 2) J b (spMap z ≫ x ≫ s)),
          t'.Shape Mat κ → t'.HasTh (𝟙 _) (fun a => z (v a)) → TMap t' t (spMap z)) :
    ∃ t : TObj g (N' ^ 2) J b s, Dense (fromSet em C t) ∧ t.Shape Mat κ ∧
      (∀ (R : Type) [CommRing R] (x : Sp R ⟶ X) (v : Ix g (N' ^ 2) → R), t.HasTh x v ↔ SecCoord M th x v) ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ X) (t' : TObj g (N' ^ 2) J b (x ≫ s)) v,
        t'.Shape Mat κ → t'.HasTh (𝟙 _) v → SecCoord M th x v → TMap t' t x := by
  choose R iR x v hx hp hv using (T.sectionCoordinateVector_exists_locally X M _ th hM).2.2
  choose t hd hs ht hu using fun p => H (R p) (x p) (v p) (hx p) (hv p)
  have uniq : ∀ (p : X) (K : Type) [Field K] [IsAlgClosed K] (z : Sp K ⟶ Sp (R p)) (s' : Sp K ⟶ Sp o)
      (t' : TObj g (N' ^ 2) J b s') (y : Sp K ⟶ X) w, z ≫ x p = y → s' = y ≫ s → t'.Shape Mat κ → t'.HasTh (𝟙 _) w →
      SecCoord M th y w → TMap t' (t p) z := by
    intro p K _ _ z s' t' y w e e' a c d
    obtain ⟨z, rfl⟩ := exists_spMap z
    subst e
    rw [Category.assoc] at e'
    subst e'
    obtain ⟨u, hu'⟩ := (Coord.secCoord_bc_scale_unique X M _ th _ _ w hM d).2.2 _
      ((Coord.secCoord_bc_scale_unique X M _ th _ _ _ hM (hv p)).1 _ z)
    refine hu p K z t' a ?_
    rw [funext hu']
    exact hasTh_unit_mul t' u c
  have lift : ∀ (K : Type) [Field K] (y : Sp K ⟶ X), ∃ (p : X) (z : Sp K ⟶ Sp (R p)), z ≫ x p = y := fun K _ y => by
    have : Subsingleton (Sp K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have := hx (y (IsLocalRing.closedPoint K))
    refine ⟨y (IsLocalRing.closedPoint K), IsOpenImmersion.lift _ y ?_, IsOpenImmersion.lift_fac _ _ _⟩
    rintro _ ⟨q, rfl⟩
    rw [Subsingleton.elim q (IsLocalRing.closedPoint K)]
    exact hp _
  obtain ⟨t₀, h₀⟩ := T.exists_thetaLevelAbelianScheme_glue_affineCover h₁ h₂ o g N' J b m X s X R x t hm hm' ho hx (fun p => ⟨p, hp p⟩) (by
    intro i i' A _ a a' u ha e hu₁
    have := hx i
    have : IsReduced (Sp A) := isReduced_of_isOpenImmersion (a ≫ x i)
    have : _root_.IsReduced A := (affine_isReduced_iff (CommRingCat.of A)).1 this
    have e₁ : a' ≫ x i' ≫ s = a ≫ x i ≫ s := by rw [← Category.assoc, ← e, Category.assoc]
    generalize hs' : a ≫ x i ≫ s = s' at u e₁ hu₁
    obtain ⟨β, rfl⟩ := exists_spMap s'
    obtain ⟨u', hu'⟩ := tpull (t i') a' _ e₁
    refine (tcomp hu' (Category.id_comp _)).1
      (T.thetaLevel_iso_unique_of_dense_common_fibres h₁ h₂ o g N' J b m A β u u' hm hm' ho (Dense.mono (fun p _ => ?_) dense_univ)).1
    obtain ⟨K, _, _, y, hy⟩ := exists_geomPt p
    obtain ⟨w, hw⟩ := tpull u y _ rfl
    refine ⟨K, _, y, w, hy, hw, (tcomp hu' rfl).2 ?_⟩
    obtain ⟨z, hz⟩ := exists_spMap (y ≫ a)
    have hw' := (tcomp hu₁ hz.symm).1 hw
    exact uniq i' K (y ≫ a') _ w (spMap z ≫ x i) _ (by rw [hz, Category.assoc, Category.assoc, e])
      (by rw [hz, ← hs']; simp only [Category.assoc]) (shape_pull hw' (hs i)) (hasTh_pull h₂ hw' (ht i))
      ((Coord.secCoord_bc_scale_unique X M _ th _ _ _ hM (hv i)).1 _ z))
  refine ⟨t₀, dense_fromSet t₀ fun p => ⟨_, x p, t p, hp p, h₀ p, hd p⟩, shape_of_fibres h₁ t₀ fun K _ _ y => ?_,
    hasTh_iff_secCoord h₁ h₂ ho ?_ t₀ M hM th fun p => ⟨R p, _, x p, v p, hx p, hp p, hv p,
      (hasTh_iff (h₀ p) (Category.id_comp _) _).1 (ht p)⟩, fun K _ _ y t' w a c d => ?_⟩
  · obtain ⟨p, z, e⟩ := lift K y
    obtain ⟨u, hu'⟩ := tpull (t p) z (y ≫ s) (by rw [← Category.assoc, e])
    exact ⟨u, (tcomp (h₀ p) e).1 hu', shape_pull hu' (hs p)⟩
  · exact le_trans (by nlinarith) (Nat.le_of_dvd ho.pos hm')
  · obtain ⟨p, z, e⟩ := lift K y
    exact (tcomp (h₀ p) e).1 (uniq p K z _ t' y w e rfl a c d)
end GlobalTheory.FamGlue
