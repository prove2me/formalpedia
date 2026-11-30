-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.Cong.geom_sum_even_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:12:24.681215+00:00
-- url     : https://prove2.me/submissions/2ba1e8f6-cafb-413b-9419-1481bd3cb20a

import Mathlib
import Definitions.hex_bb.hex_a0.Def_Development_AutomorphicArithmetic_ResidueCharacters_SumLogDivSqModPmOneLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces Formalism.MainNotions.TwistedPlaces.Cong
namespace Formalism.MainNotions.TwistedPlaces.Cong
theorem _root_.solution (x : ℤ) (hx : Odd x) (n : ℕ) :
    Even (∑ i ∈ Finset.range n, x ^ i) ↔ Even n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Int.even_add, ih, Nat.even_add_one]
    have : ¬ Even (x ^ n) := by
      rw [Int.not_even_iff_odd]; exact hx.pow
    tauto
end Formalism.MainNotions.TwistedPlaces.Cong
