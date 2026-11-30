-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.sum_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:37:10.799719+00:00
-- url     : https://prove2.me/submissions/a815d625-a41a-4f2d-a293-00bc6c36974d

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_58.hex_09.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_lc_pow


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
theorem _root_.solution (B : Base O) (k : Fin r) (K : ℕ) (e : Fin r → V) :
    ∑ m, C (if k = m then (B.ℓ : O) ^ K else 0) • e m = B.lc ^ K • e k := by
  rw [lc_pow]
  simp only [apply_ite C, map_zero, ite_smul, zero_smul]
  simp
end Formalism.ExponentWindows.E.XDivisibilityOfActions
