-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFinGlue.compat_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:54:36.043132+00:00
-- url     : https://prove2.me/submissions/32314dd1-cb1e-4bb4-856a-21d98f2f811f

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_4c.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DualMapSOfIdToRingHom
import Definitions.hex_a0.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlue
import Theorems.hex_71.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_LieFinGlue_dualMap_algebraMap_eq_dAway
import Theorems.hex_99.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_LieFinGlue_dualMap_comp_dualMap
import Theorems.hex_da.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_Chart_dAway_ext
import Theorems.hex_bf.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Chart_fromL_comp
import Theorems.hex_32.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_Chart_fromL_toL
import Theorems.hex_82.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_Chart_toL_comp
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Chart (dAway dAway_ext dAway_lift isUnit_dAway Ld toL fromL toL_comp fromL_comp fromL_toL)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFinGlue
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.LieFinGlue
theorem _root_.solution {X : Scheme.{0}} {J : Type} (f : J → R)
    (w : ∀ i, Sp (DualNumber (Localization.Away (f i))) ⟶ X)
    (hw : ∀ i j (a : Localization.Away (f i) →+* Localization.Away (f i * f j))
      (b : Localization.Away (f j) →+* Localization.Away (f i * f j)),
      a.comp (algebraMap R _) = algebraMap R _ → b.comp (algebraMap R _) = algebraMap R _ →
      spMap (dualMap a) ≫ w i = spMap (dualMap b) ≫ w j)
    (i j : J) (T : CommRingCat.{0}) (α : DualNumber (Localization.Away (f i)) →+* T)
    (β : DualNumber (Localization.Away (f j)) →+* T) (h : α.comp (dAway (f i)) = β.comp (dAway (f j))) :
    Spec.map (CommRingCat.ofHom α) ≫ w i = Spec.map (CommRingCat.ofHom β) ≫ w j := by
  have hi : IsUnit ((α.comp (dAway (f i))) (TrivSqZeroExt.inl (f i))) := (isUnit_dAway (f i)).map α
  have hj : IsUnit ((α.comp (dAway (f i))) (TrivSqZeroExt.inl (f j))) := by
    rw [h]
    exact (isUnit_dAway (f j)).map β
  have hij : IsUnit ((α.comp (dAway (f i))) (TrivSqZeroExt.inl (f i * f j))) := by
    rw [TrivSqZeroExt.inl_mul, map_mul]
    exact hi.mul hj
  obtain ⟨χ, hχ⟩ := dAway_lift (f i * f j) (α.comp (dAway (f i))) hij
  have hu : IsUnit (algebraMap R (Localization.Away (f i * f j)) (f i * f j)) :=
    IsLocalization.Away.algebraMap_isUnit (f i * f j)
  rw [map_mul] at hu
  have ui : IsUnit (algebraMap R (Localization.Away (f i * f j)) (f i)) := isUnit_of_mul_isUnit_left hu
  have uj : IsUnit (algebraMap R (Localization.Away (f i * f j)) (f j)) := isUnit_of_mul_isUnit_right hu
  let a : Localization.Away (f i) →+* Localization.Away (f i * f j) := IsLocalization.Away.lift (f i) ui
  let b : Localization.Away (f j) →+* Localization.Away (f i * f j) := IsLocalization.Away.lift (f j) uj
  have ha : a.comp (algebraMap R _) = algebraMap R _ := IsLocalization.Away.lift_comp _ ui
  have hb : b.comp (algebraMap R _) = algebraMap R _ := IsLocalization.Away.lift_comp _ uj
  have hα : χ.comp (dualMap a) = α := dAway_ext (f i) (by
    rw [RingHom.comp_assoc, ← dualMap_algebraMap_eq_dAway (f i), dualMap_comp_dualMap, ha,
      dualMap_algebraMap_eq_dAway, hχ, dualMap_algebraMap_eq_dAway])
  have hβ : χ.comp (dualMap b) = β := dAway_ext (f j) (by
    rw [RingHom.comp_assoc, ← dualMap_algebraMap_eq_dAway (f j), dualMap_comp_dualMap, hb,
      dualMap_algebraMap_eq_dAway, hχ, dualMap_algebraMap_eq_dAway, h])
  have e := hw i j a b ha hb
  rw [← hα, ← hβ, CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (Spec.map (CommRingCat.ofHom χ) ≫ ·) e
end GlobalTheory.CompanionTheory.Ar.LieFinGlue
