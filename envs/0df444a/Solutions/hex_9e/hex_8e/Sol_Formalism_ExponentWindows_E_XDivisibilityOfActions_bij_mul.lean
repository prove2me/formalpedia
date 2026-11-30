-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.bij_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:39:20.108244+00:00
-- url     : https://prove2.me/submissions/684440ca-39c6-46bf-bee4-fcde2f206e51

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
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution {a b : PowerSeries O} (ha : Function.Bijective fun v : V => a • v)
    (hb : Function.Bijective fun v : V => b • v) : Function.Bijective fun v : V => (a * b) • v := by
  have : (fun v : V => (a * b) • v) = (fun v : V => a • v) ∘ fun v : V => b • v := by
    funext v
    simp [mul_smul]
  rw [this]
  exact ha.comp hb
end Formalism.ExponentWindows.E.XDivisibilityOfActions
