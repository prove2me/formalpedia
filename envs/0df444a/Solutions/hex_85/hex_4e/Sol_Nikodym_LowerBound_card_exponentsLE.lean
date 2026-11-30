-- Prove2me | solution 1 for Nikodym.LowerBound.card_exponentsLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:29:17.887126+00:00
-- url     : https://prove2.me/submissions/4285c26c-58d5-4569-bf07-43fb8f46853c

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Theorems.hex_7c.hex_f3.Thm_Nikodym_LowerBound_sum_range_multichoose

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (d t : ℕ) : #(exponentsLE d t) = (t + d).choose d := by
  rw [exponentsLE, card_biUnion]
  · simp_rw [card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin]
    rw [sum_range_multichoose, Nat.multichoose_eq]
    have h : d + 1 + t - 1 = t + d := by omega
    rw [h, Nat.choose_symm_add]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun α hi hj ↦ ?_
    rw [mem_finsuppAntidiag] at hi hj
    exact hij (hi.1.symm.trans hj.1)
end Nikodym.LowerBound
