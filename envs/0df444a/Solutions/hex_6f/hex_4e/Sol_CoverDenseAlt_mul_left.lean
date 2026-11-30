-- Prove2me | solution 1 for CoverDenseAlt.mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:14.538416+00:00
-- url     : https://prove2.me/submissions/39a03b3f-a6f8-4e2b-9717-7cb34245bacd

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_3c.hex_20.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TopLePreimageOfEpsFibreSndComp
import Definitions.hex_62.hex_55.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_SquareZeroDeformationAdditivity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open CoverDenseAlt
namespace CoverDenseAlt
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] {Y Y' : Scheme.{0}} (k : Y' ⟶ Y) (a : Y ⟶ S)
    {a' : Y' ⟶ S} (e : k ≫ a = a') (x y : Over.mk a ⟶ G) (x' y' : Over.mk a' ⟶ G)
    (hx : k ≫ x.left = x'.left) (hy : k ≫ y.left = y'.left) : k ≫ (x * y).left = (x' * y').left := by
  subst e
  have hx' : (Over.homMk k rfl : Over.mk (k ≫ a) ⟶ Over.mk a) ≫ x = x' := by
    ext
    exact hx
  have hy' : (Over.homMk k rfl : Over.mk (k ≫ a) ⟶ Over.mk a) ≫ y = y' := by
    ext
    exact hy
  have h : (Over.homMk k rfl : Over.mk (k ≫ a) ⟶ Over.mk a) ≫ (x * y) = x' * y' := by
    rw [← hx', ← hy', Hom.mul_def, Hom.mul_def, comp_lift_assoc]
  rw [← h]
  rfl
end CoverDenseAlt
