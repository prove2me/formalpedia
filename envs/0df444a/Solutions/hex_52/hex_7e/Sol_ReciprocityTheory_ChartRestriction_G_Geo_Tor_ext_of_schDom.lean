-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.ext_of_schDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:44.862819+00:00
-- url     : https://prove2.me/submissions/bfaef8d8-e226-4950-8a97-85b9a4414b60

import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {W X Y Z : Scheme.{0}} {f g : X ⟶ Y} (s : Y ⟶ Z) [IsSeparated s] (h : f ≫ s = g ≫ s)
    (ι : W ⟶ X) [IsSchemeTheoreticallyDominant ι] (hU : ι ≫ f = ι ≫ g) : f = g := by
  have hΔ : IsClosedImmersion (pullback.diagonal s) := inferInstance
  have hi : IsClosedImmersion (pullback.snd (pullback.diagonal s) (pullback.lift f g h)) :=
    inferInstance
  have hj : (ι ≫ f) ≫ pullback.diagonal s = ι ≫ pullback.lift f g h := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      pullback.lift_fst, pullback.lift_snd, hU]
  have hji : pullback.lift (ι ≫ f) ι hj ≫ pullback.snd (pullback.diagonal s) (pullback.lift f g h) = ι :=
    pullback.lift_snd _ _ _
  have hker : (pullback.snd (pullback.diagonal s) (pullback.lift f g h)).ker = ⊥ := by
    apply le_bot_iff.mp
    have h0 := Scheme.Hom.le_ker_comp (pullback.lift (ι ≫ f) ι hj)
      (pullback.snd (pullback.diagonal s) (pullback.lift f g h))
    rw [hji, (inferInstance : IsSchemeTheoreticallyDominant ι).1] at h0
    exact h0
  have hiso : IsIso (pullback.snd (pullback.diagonal s) (pullback.lift f g h)) :=
    IsClosedImmersion.isIso_iff_ker_eq_bot.mpr hker
  have hc := pullback.condition (f := pullback.diagonal s) (g := pullback.lift f g h)
  have h1 : pullback.fst (pullback.diagonal s) (pullback.lift f g h) =
      pullback.snd (pullback.diagonal s) (pullback.lift f g h) ≫ f := by
    simpa only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      pullback.lift_fst, pullback.lift_snd] using congrArg (· ≫ pullback.fst s s) hc
  have h2 : pullback.fst (pullback.diagonal s) (pullback.lift f g h) =
      pullback.snd (pullback.diagonal s) (pullback.lift f g h) ≫ g := by
    simpa only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      pullback.lift_fst, pullback.lift_snd] using congrArg (· ≫ pullback.snd s s) hc
  exact (cancel_epi _).mp (h1.symm.trans h2)
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
