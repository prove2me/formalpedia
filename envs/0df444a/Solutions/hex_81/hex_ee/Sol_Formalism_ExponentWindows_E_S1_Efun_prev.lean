-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.Efun_prev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:26.883337+00:00
-- url     : https://prove2.me/submissions/aa6bafaa-af28-48f0-88a0-43183245187d

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_74.hex_05.Thm_Formalism_ExponentWindows_E_S1_back_prev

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
theorem _root_.solution {c : ZMod n} (hc : c ∈ Cu.cuts) :
    L.φ (c + j) (Efun Cu L j R (c + j - 1))
      = L.phiIt (c - (Cu.ell c : ZMod n) + j) (Cu.ell c) (R (c - (Cu.ell c : ZMod n))) := by
  unfold Efun
  have e : c + (j : ZMod n) - 1 - j = c - 1 := by ring
  rw [e, ← back_prev Cu hc]
  generalize back Cu (c - 1) = b
  have a : c - ((b + 1 : ℕ) : ZMod n) = c - 1 - b := by push_cast; ring
  rw [a, phiIt_succ]
  have a' : c - 1 - (b : ZMod n) + j + ((b + 1 : ℕ) : ZMod n) = c + j := by push_cast; ring
  rw [a']
end Formalism.ExponentWindows.E.S1
