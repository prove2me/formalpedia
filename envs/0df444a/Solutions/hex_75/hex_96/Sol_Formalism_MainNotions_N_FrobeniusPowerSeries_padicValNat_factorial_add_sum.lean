-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.padicValNat_factorial_add_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:22:30.436429+00:00
-- url     : https://prove2.me/submissions/34313071-f7f1-45a9-8ffd-bd93fac2409d

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) [Fact l.Prime] (m S : ℕ) :
    padicValNat l m.factorial + ∑ j ∈ range S, padicValNat l (m + 1 + j) =
      padicValNat l (m + S).factorial := by
  induction S with
  | zero => simp
  | succ n ih =>
    have h1 : (m + (n + 1)).factorial = (m + n + 1) * (m + n).factorial := by
      rw [show m + (n + 1) = m + n + 1 by omega, Nat.factorial_succ]
    have h2 : padicValNat l ((m + n + 1) * (m + n).factorial) =
        padicValNat l (m + n + 1) + padicValNat l (m + n).factorial :=
      padicValNat.mul (by omega) (Nat.factorial_ne_zero _)
    rw [Finset.sum_range_succ, h1, h2, show m + 1 + n = m + n + 1 by omega]
    omega
end Formalism.MainNotions.N.FrobeniusPowerSeries
