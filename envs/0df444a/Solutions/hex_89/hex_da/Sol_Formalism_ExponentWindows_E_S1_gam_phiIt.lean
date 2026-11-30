-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.gam_phiIt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:45:10.660645+00:00
-- url     : https://prove2.me/submissions/c6f6ff52-e06c-4fd0-a3d7-bbc1f9dab7d8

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (i i' : ZMod n) (k : ℕ) (h : i' = i + (k : ZMod n)) (v : V) :
    L.γ i' (L.phiIt i k v) = L.phiIt i k (L.γ i v) := by
  induction k generalizing i' with
  | zero => subst h; simp [Lat.phiIt]
  | succ k ih =>
    subst h
    have e : i + ((k + 1 : ℕ) : ZMod n) - 1 = i + (k : ZMod n) := by push_cast; ring
    rw [phiIt_succ, phiIt_succ, ← ih (i + (k : ZMod n)) rfl, ← e, L.comm]
end Formalism.ExponentWindows.E.S1
