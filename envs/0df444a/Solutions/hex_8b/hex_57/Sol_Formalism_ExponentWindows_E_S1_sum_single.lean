-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.sum_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:42:54.466738+00:00
-- url     : https://prove2.me/submissions/49eab416-8837-4bbe-b2d4-f083e7418bdb

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel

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
open Formalism.ExponentWindows.E.S1
variable {n : ℕ} [NeZero n] (Cu : Cuts n)
variable {O : Type} [CommRing O] {B : Base O} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V) (j : ℕ) (R : ZMod n → V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (r : ZMod n → V) (i : ZMod n) :
    (∑ c ∈ Cu.cuts, (Pi.single (c + (j : ZMod n)) (r c) : ZMod n → V)) i
      = if i - (j : ZMod n) ∈ Cu.cuts then r (i - j) else 0 := by
  rw [Finset.sum_apply]
  have : ∀ c, (Pi.single (c + (j : ZMod n)) (r c) : ZMod n → V) i
      = if i - (j : ZMod n) = c then r c else 0 := by
    intro c
    rw [Pi.single_apply]
    by_cases h : i = c + j
    · rw [if_pos h, if_pos (by rw [h]; ring)]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; ring))]
  simp only [this]
  exact Finset.sum_ite_eq _ _ _
end Formalism.ExponentWindows.E.S1
