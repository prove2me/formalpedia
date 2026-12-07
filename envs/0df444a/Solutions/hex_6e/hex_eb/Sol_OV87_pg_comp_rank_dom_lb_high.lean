-- Prove2me | solution 1 for OV87.pg_comp_rank_dom_lb_high
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:33:34.653556+00:00
-- url     : https://prove2.me/submissions/c901081d-7cd0-4a45-8d91-5e0446aa14f5

import Definitions.hex_dd.hex_68.Def_OV87
import Theorems.hex_1f.hex_12.Thm_OV87_two_mul_le_pow_two

open OV87 in
theorem solution (d a b : Nat) (hsum : a + b ≥ d + 2) :
    (2 ^ b - 1) + (2 ^ a - 1) ≥ 2 * d := by
  have ha : 2 * a ≤ 2 ^ a := two_mul_le_pow_two a
  have hb : 2 * b ≤ 2 ^ b := two_mul_le_pow_two b
  have ha1 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  omega
