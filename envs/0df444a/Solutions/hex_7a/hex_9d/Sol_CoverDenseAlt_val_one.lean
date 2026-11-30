-- Prove2me | solution 1 for CoverDenseAlt.val_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:59:31.155335+00:00
-- url     : https://prove2.me/submissions/c5fdc195-e862-44a5-948b-83a016ff69db

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_62.hex_55.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SquareZeroDeformationAdditivity
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_b2.hex_e8.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_KillsOverOfSquareZeroIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open TensorProduct
namespace CoverDenseAlt
section
variable {S : Scheme.{0}} {B : Type} [CommRing B] {b : Sp B ⟶ S} {A A' : Type} [CommRing A] [CommRing A']
  {g : B →+* A} {g' : B →+* A'}
private theorem val_eq_of_eq_spMap_comp {Z : Scheme} {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
    (z : Sp A ⟶ Z) (z' : Sp A' ⟶ Z) (e : z' = spMap φ ≫ z) (V : Z.Opens) (hz : ⊤ ≤ z ⁻¹ᵁ V)
    (hz' : ⊤ ≤ z' ⁻¹ᵁ V) (s : Γ(Z, V)) : val z' V hz' s = φ (val z V hz s) := by
  subst e
  have h0 : (⊤ : (Sp A').Opens) ≤ spMap φ ⁻¹ᵁ ⊤ := by simp
  have key : Scheme.Hom.appLE (spMap φ) ⊤ ⊤ h0 ≫ (Scheme.ΓSpecIso (CommRingCat.of A')).hom =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom ≫ CommRingCat.ofHom φ := by
    rw [← Scheme.ΓSpecIso_naturality]
    rfl
  simp only [val]
  rw [← Scheme.Hom.appLE_comp_appLE (spMap φ) z V ⊤ ⊤ hz h0, Category.assoc, key]
  rfl
variable {G : Over S} [GrpObj G] {X : Type} [AddCommGroup X] {u : splitTorus S X ⟶ G} {Y : AddSubgroup X}
  {I : Ideal B}
end
end CoverDenseAlt
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open TensorProduct
open CoverDenseAlt
variable {S : Scheme.{0}} {B : Type} [CommRing B] {b : Sp B ⟶ S} {A A' : Type} [CommRing A] [CommRing A']
  {g : B →+* A} {g' : B →+* A'}
namespace CoverDenseAlt
theorem _root_.solution {G : Over S} [GrpObj G] {W : G.left.Opens} (ho : ⊤ ≤ (1 : Over.mk b ⟶ G).left ⁻¹ᵁ W)
    (g : B →+* A) (s : Γ(G.left, W)) :
    val (A := A) (1 : Over.mk (spMap g ≫ b) ⟶ G).left W (one_in ho g) s =
      g (val (A := B) (1 : Over.mk b ⟶ G).left W ho s) := by
  exact val_eq_of_eq_spMap_comp g _ _ (isGrpPullback_one_left g) W ho (one_in ho g) s
end CoverDenseAlt
