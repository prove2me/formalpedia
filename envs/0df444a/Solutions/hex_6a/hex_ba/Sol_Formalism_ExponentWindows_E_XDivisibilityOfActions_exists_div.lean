-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.exists_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:40:44.636703+00:00
-- url     : https://prove2.me/submissions/c748dc1f-c1a3-45f5-bab3-c5e881088d7e

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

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
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution (hΛ : Function.Bijective fun v : V => Λ • v) :
    ∃ θ : ↥(L.pull (c - (ell : ZMod n)) ell) →ₗ[PowerSeries O] ↥(L.W c ell Λ),
      (∀ p, Λ • ((θ p : ↥(L.W c ell Λ)) : V) = (p : V)) ∧
      ∀ w : ↥(L.W c ell Λ), ∀ hw : Λ • (w : V) ∈ L.pull (c - (ell : ZMod n)) ell,
        θ ⟨Λ • (w : V), hw⟩ = w := by
  let f : ↥(L.W c ell Λ) →ₗ[PowerSeries O] ↥(L.pull (c - (ell : ZMod n)) ell) :=
    (LinearMap.lsmul (PowerSeries O) V Λ).restrict (fun x hx => hx)
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      apply hΛ.1
      exact congrArg Subtype.val hxy
    · intro p
      obtain ⟨w, hw⟩ := hΛ.2 (p : V)
      have hw : Λ • w = (p : V) := hw
      refine ⟨⟨w, ?_⟩, Subtype.ext hw⟩
      change Λ • w ∈ L.pull (c - (ell : ZMod n)) ell
      rw [hw]
      exact p.2
  let E := LinearEquiv.ofBijective f hf
  refine ⟨E.symm.toLinearMap, fun p => ?_, fun w hw => ?_⟩
  · have : f (E.symm p) = p := E.apply_symm_apply p
    exact congrArg Subtype.val this
  · have : E w = ⟨Λ • (w : V), hw⟩ := rfl
    change E.symm _ = w
    rw [← this, E.symm_apply_apply]
end Formalism.ExponentWindows.E.XDivisibilityOfActions
