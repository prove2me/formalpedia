-- Prove2me | solution 1 for Nikodym.LowerBound.sum_range_multichoose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:49:41.043764+00:00
-- url     : https://prove2.me/submissions/603d4621-1e57-444b-a2f1-a7b655701a6c

import Mathlib
import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (d t : ℕ) :
    ∑ k ∈ range (t + 1), d.multichoose k = (d + 1).multichoose t := by
  induction t with
  | zero => simp [Nat.multichoose_zero_right]
  | succ t ih => rw [sum_range_succ, ih, Nat.multichoose_succ_succ, add_comm]
end Nikodym.LowerBound
