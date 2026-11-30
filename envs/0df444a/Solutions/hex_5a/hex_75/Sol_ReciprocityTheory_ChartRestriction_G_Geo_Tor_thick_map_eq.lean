-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.thick_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:08:21.999128+00:00
-- url     : https://prove2.me/submissions/bbc1930c-ef2b-45c2-93eb-6520daf2fc8c

import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Theorems.hex_62.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_thick_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {R : Type} [CommRing R] {I : Ideal R} {n : ℕ} {G G' : Over (Sp R)} (ψ : G ⟶ G')
    (h : (Out.thickObj R I n G).left ⟶ (Out.thickObj R I n G').left)
    (hh : h ≫ (Out.fstG I n G').left = (Out.fstG I n G).left ≫ ψ.left) :
    h = ((Over.pullback (Out.thick R I n)).map ψ).left := by
  have hh' : h ≫ pullback.fst G'.hom (Out.thick R I n) = pullback.fst G.hom (Out.thick R I n) ≫ ψ.left := hh
  haveI := thick_mono R I n
  have m1 : ((Over.pullback (Out.thick R I n)).map ψ).left ≫ pullback.fst G'.hom (Out.thick R I n) =
      pullback.fst G.hom (Out.thick R I n) ≫ ψ.left := by
    first
    | (simp [Over.pullback]; done)
    | (simp [Over.pullback]; exact pullback.lift_fst _ _ _)
    | exact pullback.lift_fst _ _ _
  have m2 : ((Over.pullback (Out.thick R I n)).map ψ).left ≫ pullback.snd G'.hom (Out.thick R I n) =
      pullback.snd G.hom (Out.thick R I n) := by
    first
    | (simp [Over.pullback]; done)
    | (simp [Over.pullback]; exact pullback.lift_snd _ _ _)
    | exact pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [hh', m1]
  · rw [m2, ← cancel_mono (Out.thick R I n), Category.assoc,
      ← pullback.condition (f := G'.hom) (g := Out.thick R I n), reassoc_of% hh', Over.w ψ,
      pullback.condition (f := G.hom) (g := Out.thick R I n)]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
