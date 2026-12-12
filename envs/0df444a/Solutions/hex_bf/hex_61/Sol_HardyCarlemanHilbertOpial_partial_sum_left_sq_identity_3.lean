-- Prove2me | solution 3 for HardyCarlemanHilbertOpial.partial_sum_left_sq_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:36:56.932644+00:00
-- url     : https://prove2.me/submissions/eda2228f-60d8-465c-adaf-f43a7f9e83a2

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (g : Nat → Int) :
    ∀ N : Nat,
      2 * sum1 (fun k => sum1 g (k - 1) * g k) N = (sum1 g N) ^ 2 - sum1 (fun k => g k ^ 2) N
  | 0 => by simp [sum1]
  | n + 1 => by
    have ih := solution g n
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    simp only [sum1, hsub]
    grind
