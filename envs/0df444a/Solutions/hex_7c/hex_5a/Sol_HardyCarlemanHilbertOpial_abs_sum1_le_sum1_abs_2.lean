-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.abs_sum1_le_sum1_abs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:37:27.376524+00:00
-- url     : https://prove2.me/submissions/b7f996fd-9ef9-4cc7-975c-d7971ff30a88

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_b8.hex_86.Thm_HardyCarlemanHilbertOpial_abs_add_le_int

open HardyCarlemanHilbertOpial

theorem solution (d : Nat → Int) :
    ∀ k : Nat, ((sum1 d k).natAbs : Int) ≤ sum1 (fun j => ((d j).natAbs : Int)) k
  | 0 => by simp [sum1]
  | n + 1 => by
    simp only [sum1]
    have h1 := abs_add_le_int (sum1 d n) (d (n + 1))
    have h2 := solution d n
    omega
