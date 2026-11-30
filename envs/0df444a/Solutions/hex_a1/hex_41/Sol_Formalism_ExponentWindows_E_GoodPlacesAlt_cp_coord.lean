-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.cp_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:37:44.801585+00:00
-- url     : https://prove2.me/submissions/52bd293c-c27a-4923-9163-430add5998a0

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution (L : Lat B n V) {i : ZMod n} (h : L.Free i) :
    ∃ r : ℕ, Nonempty ((L.N i) ≃ₗ[PowerSeries O] (Fin r → PowerSeries O)) := by
  obtain ⟨r, e, hLI, he⟩ := h
  exact ⟨r, ⟨(LinearEquiv.ofEq _ _ he.symm).trans (Module.Basis.span hLI).equivFun⟩⟩
end Formalism.ExponentWindows.E.GoodPlacesAlt
