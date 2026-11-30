-- Prove2me | solution 1 for GlobalTheory.Published.AbelianSchemeLifts.At.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:15:45.568074+00:00
-- url     : https://prove2.me/submissions/c872d260-69af-4828-9397-2d1ff57b9a31

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.SqLift
open GlobalTheory.Published.AbelianSchemeLifts GlobalTheory.Published.AbelianSchemeLifts.At
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {hI : I ^ 2 = 0} {π : R →+* R₀} {g : ℕ}
  {A₀ : Over (Sp R₀)} [GrpObj A₀] {A' : Over (Sp R)} [GrpObj A'] {i' : A₀.left ⟶ A'.left}
namespace GlobalTheory.Published.AbelianSchemeLifts.At
theorem _root_.solution (H : At hI π) (h' : IsGrpPullback A₀ A' (spMap π) i') (hA : IsAbelianScheme A')
    (hg : SmoothOfRelativeDimension g A'.hom) {X Y : Over (Sp R)} {i : A₀.left ⟶ X.left} {j : A₀.left ⟶ Y.left}
    (h : IsPullback i A₀.hom X.hom (spMap π)) (k : IsPullback j A₀.hom Y.hom (spMap π)) (hX : Smooth X.hom)
    (hY : Smooth Y.hom) (e : schemeFil (divided₂ hI) A₀ X i h.w = schemeFil (divided₂ hI) A₀ Y j k.w) :
    ∃ e : X ≅ Y, i ≫ e.hom.left = j :=
  (H g A₀ A' i' h' hA hg).2 X Y i j h k hX hY e
end GlobalTheory.Published.AbelianSchemeLifts.At
