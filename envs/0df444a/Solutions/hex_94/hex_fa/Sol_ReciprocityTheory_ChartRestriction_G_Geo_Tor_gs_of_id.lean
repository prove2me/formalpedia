-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gs_of_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:58:51.914854+00:00
-- url     : https://prove2.me/submissions/70933e26-1be3-4753-a2c8-2351adcfaef2

import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
  IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {X X' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {Z : Scheme.{0}} {U : X.Opens} {f g : Γ(X, U)} {V : Type} [CommRing V] {p : X ⟶ Sp V} {a : V}
    (r : Z ⟶ X) (z : Z) (hz : r z ∈ U) (h : gs (𝟙 X) (r z) U f = cst p (r z) a * gs (𝟙 X) (r z) U g) :
    gs r z U f = cst (r ≫ p) z a * gs r z U g := by
  have B : ∀ {Y : Scheme.{0}} (p' : X ⟶ Y) (W : Y.Opens) (t : Γ(Y, W)) (hw : p' (r z) ∈ W),
      gs (r ≫ p') z W t = (r.stalkMap z).hom (gs p' (r z) W t) := by
    intro Y p' W t hw
    unfold gs
    rw [dif_pos (show (r ≫ p') z ∈ W from hw), dif_pos hw]
    have e := congrArg (fun φ => CommRingCat.Hom.hom φ ((CommRingCat.Hom.hom (p'.app W)) t))
      (Scheme.Hom.germ_stalkMap r (p' ⁻¹ᵁ W) z hw)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
    rw [e]
    first
    | rfl
    | (simp only [Scheme.comp_app, CommRingCat.hom_comp, RingHom.comp_apply]; rfl)
    | (simp only [Scheme.comp_app, CommRingCat.hom_comp, RingHom.comp_apply]; done)
  have A : ∀ (W : X.Opens) (t : Γ(X, W)) (hw : r z ∈ W),
      gs r z W t = (r.stalkMap z).hom (gs (𝟙 X) (r z) W t) := by
    intro W t hw
    have e := B (𝟙 X) W t hw
    rwa [Category.comp_id] at e
  have C : cst (r ≫ p) z a = (r.stalkMap z).hom (cst p (r z) a) := by
    unfold cst
    exact B p ⊤ _ trivial
  rw [A U f hz, A U g hz, C, h, map_mul]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
