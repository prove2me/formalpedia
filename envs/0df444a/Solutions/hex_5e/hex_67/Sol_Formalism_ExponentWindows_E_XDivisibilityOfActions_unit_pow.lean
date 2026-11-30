-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.unit_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:37:11.774557+00:00
-- url     : https://prove2.me/submissions/8a754f55-81b0-4239-8cac-d0b050e95eb5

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
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ} {Λ : PowerSeries O} {r : ℕ}
  (S : LevelData L c ell Λ r)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution {s s' : ℕ} (h : ∀ e : S.Lv, B.p s' • e ∈ S.Nl s → e ∈ S.Nl s) (g : ℕ) {e : S.Lv}
    (he : B.p s' ^ g • e ∈ S.Nl s) : e ∈ S.Nl s := by
  induction g with
  | zero => simpa using he
  | succ g ih =>
    apply ih
    apply h
    rwa [smul_smul, ← pow_succ']
end Formalism.ExponentWindows.E.XDivisibilityOfActions
