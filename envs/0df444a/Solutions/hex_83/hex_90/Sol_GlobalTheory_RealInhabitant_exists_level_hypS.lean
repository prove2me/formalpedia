-- Prove2me | solution 1 for GlobalTheory.RealInhabitant.exists_level_hypS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:25:36.45815+00:00
-- url     : https://prove2.me/submissions/e12a32ab-fe48-4ce9-879a-be333287eb60

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Theorems.hex_03.hex_18.Thm_GlobalTheory_RealInhabitant_exists_finite_level
import Theorems.hex_7d.hex_21.Thm_GlobalTheory_RealInhabitant_arithBase
import Theorems.hex_a4.hex_0e.Thm_GlobalTheory_RealInhabitant_isUnit_three_subalgebra
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_2a.hex_29.Thm_GlobalTheory_CMCurve_isElliptic_eisensteinCurve
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8c.hex_42.Thm_GlobalTheory_TorsionGenerators_IsGenSystem_pow_eq_one
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_ad.hex_b0.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_baseChange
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
import Theorems.hex_e0.hex_40.Thm_GlobalTheory_ZH_CubeRootAut_hypS_eisensteinCurve
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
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
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.RealInhabitant
open TorsionGenerators NumberField
namespace GlobalTheory.RealInhabitant
theorem _root_.solution (hL : Laws) (m : ℕ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K)
    (R : Subalgebra (IntThird K) K) (ze : (IntThird K)ˣ) (P : PolAV (Sp R)), R.FG ∧ P.g = 1 ∧ HypS P.A P.L ∧
    Nonempty (Out.Level P (3 ^ (m + 1)) (unitOn (Units.map (algebraMap (IntThird K) R).toMonoidHom ze))) := by
  let Q := AlgebraicClosure ℚ
  let R₀ := Localization.Away (3 : ℤ)
  have h₀ : IsUnit (3 : R₀) := by
    simpa only [map_ofNat] using IsLocalization.Away.algebraMap_isUnit (S := R₀) (3 : ℤ)
  have := CMCurve.isElliptic_eisensteinCurve h₀
  have lf : ∀ (B : Type) [CommRing B], IsUnit (3 : B) → Nonempty (R₀ →+* B) := fun B _ h =>
    ⟨IsLocalization.Away.lift (3 : ℤ) (g := Int.castRingHom B) (by simpa using h)⟩
  obtain ⟨t⟩ := lf Q (Ne.isUnit three_ne_zero)
  have hM : 0 < 3 ^ (m + 1) := by positivity
  have : NeZero (3 ^ (m + 1)) := ⟨hM.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Q (3 ^ (m + 1))
  obtain ⟨s, hs, H⟩ := exists_finite_level hL t (WeierstrassCurve.ellPolAV (CMCurve.eisensteinCurve R₀))
    (Nat.cast_ne_zero.2 hM.ne') (hζ.isUnit_unit hM.ne')
  have : Finite (insert ζ s : Set Q) := (hs.insert _).to_subtype
  have : Algebra.IsAlgebraic ℚ Q := AlgebraicClosure.isAlgebraic ℚ
  let K := IntermediateField.adjoin ℚ (insert ζ s)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin fun y _ =>
    (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have : NumberField K := {}
  let z : K := ⟨ζ, IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)⟩
  have hz : IsPrimitiveRoot z (3 ^ (m + 1)) :=
    IsPrimitiveRoot.of_map_of_injective (f := algebraMap K Q) hζ (algebraMap K Q).injective
  let z' : 𝓞 K := ⟨z, hz.isIntegral hM⟩
  have hz' : IsUnit z' := IsUnit.of_pow_eq_one (Subtype.ext hz.pow_eq_one) hM.ne'
  let ze : (IntThird K)ˣ := (hz'.map (algebraMap (𝓞 K) (IntThird K))).unit
  let R : Subalgebra (IntThird K) K := Algebra.adjoin _ (Subtype.val ⁻¹' s)
  have hR : R.FG := Subalgebra.fg_def.2 ⟨_, hs.preimage Subtype.val_injective.injOn, rfl⟩
  have := (arithBase K).ded
  have : IsNoetherianRing R := isNoetherianRing_of_fg hR
  have h3 : IsUnit (3 : R) := isUnit_three_subalgebra R
  have := CMCurve.isElliptic_eisensteinCurve h3
  obtain ⟨j⟩ := lf R h3
  let io : R →+* Q := (algebraMap K Q).comp R.toSubring.subtype
  have hio : Function.Injective io := Subtype.val_injective.comp Subtype.val_injective
  let zR : R := ⟨z, R.algebraMap_mem ze⟩
  have hω : IsPrimitiveRoot (zR ^ 3 ^ m) 3 :=
    (IsPrimitiveRoot.of_map_of_injective (f := io) hζ hio).pow hM (pow_succ 3 m)
  have hω' : (zR ^ 3 ^ m) ^ 2 + zR ^ 3 ^ m + 1 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    linear_combination this
  refine ⟨K, inferInstance, inferInstance, R, ze, WeierstrassCurve.ellPolAV (CMCurve.eisensteinCurve R), hR, rfl,
    CubeRootAut.hypS_eisensteinCurve hL.cube hω', H R io j _ hio
      (IsLocalization.ringHom_ext (Submonoid.powers (3 : ℤ)) (RingHom.ext_int _ _)) (fun y hy => ?_) (Units.ext rfl)
      (by rw [Nat.cast_pow]; exact h3.pow _) _ _ (WeierstrassCurve.ellPolAV_baseChange _ j ?_)⟩
  · exact ⟨⟨⟨y, IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hy)⟩, Algebra.subset_adjoin hy⟩, rfl⟩
  · ext <;> simp [CMCurve.eisensteinCurve]
end GlobalTheory.RealInhabitant
