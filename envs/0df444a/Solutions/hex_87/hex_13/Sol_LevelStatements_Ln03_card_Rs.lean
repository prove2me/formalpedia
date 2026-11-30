-- Prove2me | solution 1 for LevelStatements.Ln03.card_Rs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:58.829938+00:00
-- url     : https://prove2.me/submissions/0fdb10ed-9dae-42fe-a0a5-fc925680543e

import Mathlib
import Definitions.hex_22.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_EmultiplicityEqValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LevelStatements LevelStatements.Ln03
open Polynomial
variable {l : ℕ} [Fact l.Prime]
variable {LL : Type*} [Field LL] [CharZero LL]
namespace LevelStatements.Ln03
theorem _root_.solution {n : ℕ} {ζ : LL} (hζ : IsPrimitiveRoot ζ (l ^ n)) (s : ℕ) (hs : s < n) :
    (primitiveRoots (l ^ (s + 1)) LL).card = (l - 1) * l ^ s := by
  have hl := (Fact.out : l.Prime)
  have hpos : 0 < l ^ n := pow_pos hl.pos n
  have hprod : l ^ n = l ^ (n - (s + 1)) * l ^ (s + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h := hζ.pow hpos hprod
  rw [h.card_primitiveRoots, Nat.totient_prime_pow_succ hl, mul_comm]
end LevelStatements.Ln03
