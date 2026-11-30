-- Prove2me | solution 1 for N4Code.w5_eq_w5Arg_of_Y5WeightCond
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:37:20.287559+00:00
-- url     : https://prove2.me/submissions/ba7dc8cb-9ea5-4468-a80c-06534ba4c722

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (w3 w5 w6 : ℕ)
    (hpar35 : Even (count C 5) ↔ Even (count C 6)) (h : Y5WeightCond C w3 w5 w6) :
    w5 = w5Arg C w6 := by
  have heq : count C 6 + 2 * w5 = count C 5 + 2 * w6 := h.1
  unfold w5Arg
  by_cases h56 : count C 5 ≤ count C 6
  · have hsub_even : Even (count C 6 - count C 5) := by
      exact (Nat.even_sub h56).2 hpar35.symm
    rcases hsub_even with ⟨k, hk⟩
    have hk2 : count C 6 - count C 5 = 2 * k := by omega
    have hdiv : (count C 6 - count C 5) / 2 = k := by
      rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
    rw [if_pos h56, hdiv]
    have hw : 2 * w5 = 2 * (w6 - k) := by omega
    have hk_le : k ≤ w6 := by omega
    omega
  · have hsub_even : Even (count C 5 - count C 6) := by
      exact (Nat.even_sub (le_of_lt (lt_of_not_ge h56))).2 hpar35
    rcases hsub_even with ⟨k, hk⟩
    have hk2 : count C 5 - count C 6 = 2 * k := by omega
    have hdiv : (count C 5 - count C 6) / 2 = k := by
      rw [hk2, Nat.mul_div_right k (by decide : 0 < 2)]
    rw [if_neg h56, hdiv]
    have hw : 2 * w5 = 2 * (k + w6) := by omega
    omega
end N4Code
