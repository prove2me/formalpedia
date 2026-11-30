-- Prove2me | solution 1 for P2M_FubiniStudyChowHeightFormula__Adr_exists_hom_of_le_9c718960a0ca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:16:01.595058+00:00
-- url     : https://prove2.me/submissions/b04d72d9-2dd8-4177-8515-b949f056c007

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
theorem _root_.solution (U : X.affineOpens) {B : Type} [CommRing B] (x : Sp B ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U.1) :
    ∃ f : Sec s U.1 →+* B, spMap f ≫ affPt s U = x := by
  have hr : Set.range x ⊆ Set.range (affPt s U) := by
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ x ⁻¹ᵁ U.1 := h trivial
    show _ ∈ Set.range U.2.fromSpec
    rw [U.2.range_fromSpec]
    exact hp
  let y := IsOpenImmersion.lift (affPt s U) x hr
  refine ⟨(Spec.preimage y).hom, ?_⟩
  have e : spMap (Spec.preimage y).hom = y := Spec.map_preimage y
  rw [e]
  exact IsOpenImmersion.lift_fac _ _ _
end FubiniStudyChowHeightFormula₂.Adr
