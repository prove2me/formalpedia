-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums.mod_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:09:21.45022+00:00
-- url     : https://prove2.me/submissions/8f249313-168a-43cd-b15b-329a2ecdc0e9

import Mathlib
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
open Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
namespace Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
theorem _root_.solution (m l : ℕ) (hm : 4 ≤ m) (h : (l : ZMod m) = 1 ∨ (l : ZMod m) = -1) :
    l % m = 1 ∨ (l + 1) % m = 0 := by
  rcases h with h | h
  · left
    have h' : ((l : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by rw [h, Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    rw [h', Nat.mod_eq_of_lt (by omega : 1 < m)]
  · right
    have h' : ((l + 1 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by
      push_cast
      rw [h]
      ring
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    rw [h', Nat.zero_mod]
end Formalism.MainNotions.UnusedSlot33.PrimeReciprocalSums
