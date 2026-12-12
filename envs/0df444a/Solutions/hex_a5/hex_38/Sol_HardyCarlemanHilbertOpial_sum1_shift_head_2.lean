-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_shift_head
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:41:37.841011+00:00
-- url     : https://prove2.me/submissions/90d4f286-781c-44f5-bf03-959510de13c7

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (f : Nat → Int) :
    ∀ m : Nat, sum1 f (m + 1) = f 1 + sum1 (fun k => f (k + 1)) m
  | 0 => by simp [sum1]
  | r + 1 => by
    have ih := solution f r
    rw [sum1, ih, sum1]; omega
