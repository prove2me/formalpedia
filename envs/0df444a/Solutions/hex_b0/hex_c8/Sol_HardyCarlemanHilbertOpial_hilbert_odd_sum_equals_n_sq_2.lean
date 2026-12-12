-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.hilbert_odd_sum_equals_n_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T12:30:37.794478+00:00
-- url     : https://prove2.me/submissions/88dad478-7f9f-4114-9283-008d75ff067f

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution :
    ∀ N : Nat, sum1 (fun m => 2 * (m : Int) - 1) N = (N : Int) ^ 2
  | 0 => by simp [sum1]
  | n + 1 => by
    simp only [sum1, solution n]
    have hcast : (((n + 1 : Nat) : Int)) = (n : Int) + 1 := by omega
    rw [hcast]; grind
