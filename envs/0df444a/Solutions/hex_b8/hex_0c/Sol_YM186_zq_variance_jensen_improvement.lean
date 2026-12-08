-- Prove2me | solution 1 for YM186.zq_variance_jensen_improvement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:10:33.404133+00:00
-- url     : https://prove2.me/submissions/f2c66d0d-0f9c-42c8-9814-7ab22c94e1c1

import Theorems.hex_fc.hex_94.Thm_YM186_nat_two_mul_c

open YM186

theorem solution (eH hOsc : Nat) (h : eH ≤ hOsc) :
    hOsc + eH ≤ 2 * hOsc := by
  have h1 : hOsc + eH ≤ hOsc + hOsc := Nat.add_le_add_left h hOsc
  exact (nat_two_mul_c hOsc).symm ▸ h1
