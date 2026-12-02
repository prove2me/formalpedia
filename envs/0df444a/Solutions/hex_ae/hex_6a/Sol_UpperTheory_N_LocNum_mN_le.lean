-- Prove2me | solution 1 for UpperTheory.N.LocNum.mN_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:03:57.342929+00:00
-- url     : https://prove2.me/submissions/9242e7c4-313f-4a12-b7a3-b5d80ca0e7ad

import Mathlib
import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.LocNum
namespace UpperTheory.N.LocNum
theorem _root_.solution (l s h : ℕ) (hl : l.Prime) : LocalSituation.mN l s (h + h) ≤ 2 * s + Nat.log l (2 * h) + 2 := by
  have hn0 : LocalSituation.n0 l (h + h) ≤ Nat.log l (2 * h) + 1 := by
    refine Nat.sInf_le ?_
    have h1 := Nat.lt_pow_succ_log_self hl.one_lt (2 * h)
    have h2 : 1 ≤ l - 1 := by have := hl.two_le; omega
    show h + h ≤ l ^ (Nat.log l (2 * h) + 1) * (l - 1)
    calc h + h = 2 * h := by ring
      _ ≤ l ^ (Nat.log l (2 * h) + 1) := h1.le
      _ ≤ _ := Nat.le_mul_of_pos_right _ h2
  unfold LocalSituation.mN; omega
end UpperTheory.N.LocNum
