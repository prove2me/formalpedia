-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.sum1_lin_comb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:42:45.426589+00:00
-- url     : https://prove2.me/submissions/569fa244-b1c3-4879-bf9e-f950ae376827

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (c1 c2 : Int) (f g : Nat → Int) :
    ∀ M : Nat, sum1 (fun k => c1 * f k - c2 * g k) M = c1 * sum1 f M - c2 * sum1 g M
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := solution c1 c2 f g m
    simp only [sum1]; grind
