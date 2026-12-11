-- Prove2me | solution 1 for SchurWeylQmc.qmc3_case_m1_eq_l1_n2_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:07:50.565327+00:00
-- url     : https://prove2.me/submissions/8126779d-cde6-4ceb-9c61-092ffd67797b

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution
    (m2 b l1 l2 l3 : Int)
    (_hm : l1 ≥ m2 ∧ m2 ≥ 0) (hb : b ≥ 0 ∧ l1 ≥ b)
    (_hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = l1 + m2 + b)
    (hweyl : l3 ≤ m2) (hweyl_b : l3 ≤ b) :
    qmc3Gain2 l1 m2 0 b 0 0 l1 l2 l3 ≤ 2 * (l1 + m2) := by
  have hl2 : l2 = m2 + b - l3 := by omega
  have hid : 2 * (l1 + m2) - qmc3Gain2 l1 m2 0 b 0 0 l1 l2 l3
      = 2 * (l1 - b) + 2 * (m2 - l3) * (b - l3 + 1) := by
    unfold qmc3Gain2 c2_3
    rw [hl2]
    grind
  have hprod : 0 ≤ 2 * (m2 - l3) * (b - l3 + 1) := Int.mul_nonneg (by omega) (by omega)
  omega
