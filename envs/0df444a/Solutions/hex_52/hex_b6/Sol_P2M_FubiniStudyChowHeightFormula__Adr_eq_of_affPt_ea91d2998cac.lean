-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_eq_of_affPt_ea91d2998cac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:15.476123+00:00
-- url     : https://prove2.me/submissions/ba01a550-7070-45c0-9c9f-c10c61e2e4ed

import Mathlib
import Definitions.hex_5f.hex_0e.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdj
import Definitions.hex_8e.hex_f0.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_IsNilpotentOfIsNilDP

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
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}
namespace FubiniStudyChowHeightFormula₂.Adr
theorem _root_.solution (U : X.affineOpens) {B : Type} [CommRing B] {f g : Sec s U.1 →+* B}
    (h : spMap f ≫ affPt s U = spMap g ≫ affPt s U) : f = g := by
  have h1 : spMap f = spMap g := (cancel_mono (affPt s U)).1 h
  have h2 : CommRingCat.ofHom f = CommRingCat.ofHom g := Spec.map_injective h1
  exact congrArg CommRingCat.Hom.hom h2
end FubiniStudyChowHeightFormula₂.Adr
