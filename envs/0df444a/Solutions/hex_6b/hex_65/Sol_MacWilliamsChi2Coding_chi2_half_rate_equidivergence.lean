-- Prove2me | solution 1 for MacWilliamsChi2Coding.chi2_half_rate_equidivergence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:36:36.864154+00:00
-- url     : https://prove2.me/submissions/4618cf2b-a52e-4800-9376-64d759e5408e

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_84.hex_4a.Thm_MacWilliamsChi2Coding_nat_pow_inj_right

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (q n k XC XCp : Nat)
    (hq : 2 ≤ q) (hpos : 0 < XCp)
    (hratio : XC * q ^ (2 * k) = XCp * q ^ n) :
    XC = XCp ↔ 2 * k = n := by
  constructor
  · intro heq
    rw [heq] at hratio
    have hpow : q ^ (2 * k) = q ^ n := Nat.eq_of_mul_eq_mul_left hpos hratio
    exact nat_pow_inj_right q (2 * k) n hq hpow
  · intro hhalf
    rw [hhalf] at hratio
    have hqpow : 0 < q ^ n := Nat.pow_pos (by omega)
    exact Nat.eq_of_mul_eq_mul_right hqpow hratio
