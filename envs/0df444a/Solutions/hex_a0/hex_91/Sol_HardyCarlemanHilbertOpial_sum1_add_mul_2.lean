-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:38:29.437953+00:00
-- url     : https://prove2.me/submissions/84adff4b-51a0-4a82-b2a9-7daf12dc675c

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (u v w : Nat → Int) :
    ∀ N : Nat,
      sum1 (fun k => (u k + v k) * w k) N
        = sum1 (fun k => u k * w k) N + sum1 (fun k => v k * w k) N
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := solution u v w m
    simp only [sum1]; grind
