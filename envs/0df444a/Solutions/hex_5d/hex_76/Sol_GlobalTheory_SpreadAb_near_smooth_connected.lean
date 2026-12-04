-- Prove2me | solution 1 for GlobalTheory.SpreadAb.near_smooth_connected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:41:26.167393+00:00
-- url     : https://prove2.me/submissions/5d6e3f7f-c9dd-496c-b93f-9bcd6760904d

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
import Theorems.hex_e5.hex_a8.Thm_GlobalTheory_SpreadAb_toFrac_comp
import Theorems.hex_a8.hex_f9.Thm_GlobalTheory_SpreadAb_near_of_away
import Theorems.hex_97.hex_a9.Thm_GlobalTheory_SpreadAb_isProper_of_isProjOver
import Theorems.hex_39.hex_cd.Thm_GlobalTheory_ConnOpen_geometricallyConnected_near
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_81.hex_90.Thm_GlobalTheory_SmoothNearFibre_exists_smoothOfRelativeDimension_of_isUnit
import Theorems.hex_32.hex_cf.Thm_GlobalTheory_generic_flatness_scheme
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
theorem _root_.solution (R K : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] {X Z : Scheme.{0}} {p : X ⟶ Sp K} {s : Z ⟶ Sp R} {φ : X ⟶ Z} (hs : IsProjOver s)
    (h : IsPullback φ p s (spMap (algebraMap R K))) (g : ℕ) (hg : SmoothOfRelativeDimension g p)
    (hc : GeometricallyConnected p) :
    ∃ f : R, f ≠ 0 ∧ ∀ (R' : Type) [CommRing R'] (c : R →+* R'), IsUnit (c f) →
      SmoothOfRelativeDimension g (pullback.snd s (spMap c)) ∧ GeometricallyConnected (pullback.snd s (spMap c)) := by
  have hpr : IsProper s := isProper_of_isProjOver hs
  have : MorphismProperty.RespectsIso (C := Scheme.{0}) @GeometricallyConnected := by
    rw [GeometricallyConnected.eq_geometrically]; infer_instance
  have : MorphismProperty.RespectsIso (C := Scheme.{0}) (@SmoothOfRelativeDimension g) :=
    @MorphismProperty.IsStableUnderBaseChange.respectsIso _ _ _ (smoothOfRelativeDimension_isStableUnderBaseChange g)
  obtain ⟨f₁, hf₁, H₁⟩ := GlobalTheory.generic_flatness_scheme R Z s inferInstance inferInstance
  obtain ⟨f₂, hf₂, H₂⟩ := near_of_away (@SmoothOfRelativeDimension g) R K hf₁ s
    (GlobalTheory.SmoothNearFibre.exists_smoothOfRelativeDimension_of_isUnit _ _ _ g K (toFrac R K hf₁) inferInstance (H₁ _ _ (IsLocalization.Away.algebraMap_isUnit f₁))
      ((iff_iterated (@SmoothOfRelativeDimension g) _ _ (toFrac_comp R K hf₁) h).1 hg))
  have hsm := (H₂ (Localization.Away f₂) _ (IsLocalization.Away.algebraMap_isUnit f₂)).2
  obtain ⟨f₃, hf₃, H₃⟩ := near_of_away @GeometricallyConnected R K hf₂ s
    (GlobalTheory.ConnOpen.geometricallyConnected_near _ _ _ K (toFrac R K hf₂) (ProjSpace.isProjOver_pullback_snd _ hs)
      (SmoothOfRelativeDimension.smooth g _)
      ((iff_iterated @GeometricallyConnected _ _ (toFrac_comp R K hf₂) h).1 hc))
  exact ⟨f₃, hf₃, fun R' _ c hc => ⟨(H₂ R' c (H₃ R' c hc).1).2, (H₃ R' c hc).2⟩⟩
end GlobalTheory.SpreadAb
