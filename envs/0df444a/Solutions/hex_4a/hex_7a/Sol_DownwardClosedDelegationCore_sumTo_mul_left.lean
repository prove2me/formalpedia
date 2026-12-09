-- Prove2me | solution 1 for DownwardClosedDelegationCore.sumTo_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:59:07.744507+00:00
-- url     : https://prove2.me/submissions/8325ea3b-488d-4171-842e-68497973a251

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem solution (d : Nat) (c : Int) (f : Nat → Int) :
    sumTo d (fun k => c * f k) = c * sumTo d f := by
  induction d with
  | zero => unfold sumTo; rfl
  | succ d ih => unfold sumTo; rw [ih, Int.mul_add]
