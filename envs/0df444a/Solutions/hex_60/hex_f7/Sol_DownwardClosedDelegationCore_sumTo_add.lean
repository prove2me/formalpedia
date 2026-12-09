-- Prove2me | solution 1 for DownwardClosedDelegationCore.sumTo_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:58:51.123583+00:00
-- url     : https://prove2.me/submissions/84b80daf-853a-4a96-b994-999ee0049da4

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q
import Theorems.hex_8b.hex_85.Thm_DownwardClosedDelegationCore_sumTo_succ

open DownwardClosedDelegationCore

theorem solution (d : Nat) (f g : Nat → Int) :
    sumTo d (fun k => f k + g k) = sumTo d f + sumTo d g := by
  induction d with
  | zero => unfold sumTo; rfl
  | succ d ih => rw [sumTo_succ, sumTo_succ, sumTo_succ, ih]; omega
