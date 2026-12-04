-- Prove2me | solution 1 for GlobalTheory.AmpleNear.exists_isAffineHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:01:04.302952+00:00
-- url     : https://prove2.me/submissions/706b632f-5a78-42c8-b611-3381292c0004

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FirstCohomologyVanishesOfIsoOfIsGen
import Definitions.hex_6c.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SerreVanishingH1Twist
import Definitions.hex_de.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSectionLiftFibreNoFirstCohomologyStatement
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPwOfAffineLoci
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_db.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RelAmpleNearFibreFlatProjective
import Theorems.hex_71.hex_9f.Thm_GlobalTheory_AmpleNear_isAffineHom_of_locallyQuasiFinite
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw TopologicalSpace
open GlobalTheory GlobalTheory.AmpleNear
variable {Y Y' W P S T : Scheme.{0}}
namespace GlobalTheory.AmpleNear
theorem _root_.solution (f : Y ⟶ S) [IsProper f] (j : W ⟶ Y) [IsOpenImmersion j]
    (q : P ⟶ S) [IsSeparated q] (φ : W ⟶ P) [LocallyOfFiniteType φ] (hφ : φ ≫ q = j ≫ f)
    (t : T ⟶ S) [IsAffineHom t] [IsOpenImmersion t] (π : Y' ⟶ Y) (f' : Y' ⟶ T)
    (h : IsPullback π f' f t) (hπ : ∀ y, π y ∈ j ''ᵁ φ.quasiFiniteLocus) :
    ∃ ρ : Y' ⟶ W, ρ ≫ j = π ∧ IsAffineHom (ρ ≫ φ) := by
  have : IsProper f' := MorphismProperty.of_isPullback (P := @IsProper) h ‹_›
  have : IsOpenImmersion π := MorphismProperty.of_isPullback (P := @IsOpenImmersion) h.flip ‹_›
  have hr : Set.range π ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, -, hw⟩ := hπ y
    exact ⟨w, hw⟩
  have e := IsOpenImmersion.lift_fac j π hr
  refine ⟨IsOpenImmersion.lift j π hr, e, ?_⟩
  generalize IsOpenImmersion.lift j π hr = ρ at e
  subst e
  have : IsOpenImmersion ρ := .of_comp ρ j
  have : LocallyQuasiFinite (ρ ≫ φ) := by
    rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff, Scheme.Hom.quasiFiniteLocus_comp]
    refine top_le_iff.1 fun y _ => ?_
    obtain ⟨w, hw, e⟩ := hπ y
    obtain rfl : w = ρ y := j.injective (e.trans (Scheme.Hom.comp_apply _ _ _))
    exact hw
  exact isAffineHom_of_locallyQuasiFinite _ f' q t
    (by rw [Category.assoc, hφ, ← Category.assoc, h.w])
end GlobalTheory.AmpleNear
