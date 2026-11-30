-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.eq_one_of_pow_eq_le_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:05:42.431769+00:00
-- url     : https://prove2.me/submissions/4dfde912-7aa8-4fb0-bdb3-4ce6fd31a622

import Mathlib
import Definitions.hex_0a.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_EqOneOfPowEqLeExponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
namespace GlobalTheory.CompanionTheory.Ar.Cmp
theorem _root_.solution {a n m : ℕ} (ha : a ≠ 0) (h : a ^ n = m) (hm : m ≤ n) : a = 1 := by
  by_contra h1
  have h2 : 1 < a := by omega
  have := Nat.lt_pow_self (n := n) h2
  omega
end GlobalTheory.CompanionTheory.Ar.Cmp
