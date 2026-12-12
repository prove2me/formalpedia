-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.hilbert_odd_sum_equals_n_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T12:00:03.43497+00:00
-- url     : https://prove2.me/submissions/5ff2fa5d-0895-40f1-bcac-cf20a89443ee

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution :
    ∀ N : Nat, sum1 (fun m => 2 * (m : Int) - 1) N = (N : Int) ^ 2 := by
  intro N
  induction N with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1, ih]; push_cast
    grind
