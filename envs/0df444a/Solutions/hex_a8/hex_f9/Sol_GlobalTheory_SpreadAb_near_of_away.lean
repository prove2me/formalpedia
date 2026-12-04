-- Prove2me | solution 1 for GlobalTheory.SpreadAb.near_of_away
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:31:44.205829+00:00
-- url     : https://prove2.me/submissions/7940424a-61d7-476c-ad52-d0eaf41f5c29

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GrpObjOfDenseOpen
import Definitions.hex_85.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FlatOfIsSchemeTheoreticallyDominantOfFractionRing
import Definitions.hex_aa.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericFlatnessScheme
import Definitions.hex_ab.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmoothOfRelDimOfIsUnitProperFlat
import Definitions.hex_db.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeometricallyConnectedOpenConditionSmoothProject
import Definitions.hex_2e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MorphismsGenericSpreadOut
import Definitions.hex_1a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianSchemeAway
import Theorems.hex_0b.hex_5c.Thm_GlobalTheory_SpreadAb_iff_iterated
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.SpreadAb
namespace GlobalTheory.SpreadAb
theorem _root_.solution (P : MorphismProperty Scheme.{0}) [P.RespectsIso] (R K : Type) [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] {f : R} (hf : f ≠ 0) {Z : Scheme.{0}} (s : Z ⟶ Sp R)
    (h : ∃ f₁ : Localization.Away f, toFrac R K hf f₁ ≠ 0 ∧ ∀ (R' : Type) [CommRing R']
      (φ : Localization.Away f →+* R'), IsUnit (φ f₁) →
        P (pullback.snd (pullback.snd s (spMap (algebraMap R (Localization.Away f)))) (spMap φ))) :
    ∃ f₂ : R, f₂ ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (φ : R →+* R'), IsUnit (φ f₂) →
      IsUnit (φ f) ∧ P (pullback.snd s (spMap φ)) := by
  obtain ⟨f₁, h₁, H⟩ := h
  obtain ⟨⟨a, u⟩, hu⟩ := IsLocalization.surj (Submonoid.powers f) f₁
  have hunit := IsLocalization.map_units (Localization.Away f) u
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero, hunit.mul_left_eq_zero] at hu
    exact h₁ (by rw [hu, map_zero])
  refine ⟨f * a, mul_ne_zero hf ha, fun R' _ φ hφ => ?_⟩
  rw [map_mul, IsUnit.mul_iff] at hφ
  refine ⟨hφ.1, ?_⟩
  let d : Localization.Away f →+* R' := IsLocalization.Away.lift f hφ.1
  have hd : d.comp (algebraMap R _) = φ := IsLocalization.Away.lift_comp _ _
  refine (iff_iterated P _ d hd (IsPullback.of_hasPullback _ _)).2 (H R' d ?_)
  have e := congrArg d hu
  rw [map_mul, ← RingHom.comp_apply d (algebraMap R _) a, hd] at e
  exact isUnit_of_mul_isUnit_left (e ▸ hφ.2)
end GlobalTheory.SpreadAb
