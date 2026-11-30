-- Prove2me | solution 1 for N4Code.w5Arg_reflect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:27.444574+00:00
-- url     : https://prove2.me/submissions/3c6347b2-4fd9-4631-8c80-57c9b7a03bce

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w3 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6) :
    w5Arg C (w3 + (count C 6 - count C 3) / 2) = w5ArgY3 C w3 := by
  unfold w5Arg w5ArgY3
  have hsub53 : Even (count C 5 - count C 3) := (Nat.even_sub h35).2 hpar53
  have hsub63 : Even (count C 6 - count C 3) := (Nat.even_sub h36).2 (hpar35.symm.trans hpar53)
  rcases hsub53 with ⟨k53, hk53⟩
  rcases hsub63 with ⟨k63, hk63⟩
  have hk53' : count C 5 - count C 3 = 2 * k53 := by omega
  have hk63' : count C 6 - count C 3 = 2 * k63 := by omega
  have hdiv53 : (count C 5 - count C 3) / 2 = k53 := by
    rw [hk53', Nat.mul_div_right k53 (by decide : 0 < 2)]
  have hdiv63 : (count C 6 - count C 3) / 2 = k63 := by
    rw [hk63', Nat.mul_div_right k63 (by decide : 0 < 2)]
  rw [hdiv53, hdiv63]
  by_cases h56 : count C 5 ≤ count C 6
  · have hsub65 : Even (count C 6 - count C 5) := (Nat.even_sub h56).2 hpar35.symm
    rcases hsub65 with ⟨k65, hk65⟩
    have hk65' : count C 6 - count C 5 = 2 * k65 := by omega
    have hdiv65 : (count C 6 - count C 5) / 2 = k65 := by
      rw [hk65', Nat.mul_div_right k65 (by decide : 0 < 2)]
    rw [if_pos h56, hdiv65]
    omega
  · have hsub56 : Even (count C 5 - count C 6) :=
      (Nat.even_sub (le_of_lt (lt_of_not_ge h56))).2 hpar35
    rcases hsub56 with ⟨k56, hk56⟩
    have hk56' : count C 5 - count C 6 = 2 * k56 := by omega
    have hdiv56 : (count C 5 - count C 6) / 2 = k56 := by
      rw [hk56', Nat.mul_div_right k56 (by decide : 0 < 2)]
    rw [if_neg h56, hdiv56]
    omega
end N4Code
