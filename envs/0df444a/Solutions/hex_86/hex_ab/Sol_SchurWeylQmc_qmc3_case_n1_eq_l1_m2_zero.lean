-- Prove2me | solution 1 for SchurWeylQmc.qmc3_case_n1_eq_l1_m2_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:08:07.475601+00:00
-- url     : https://prove2.me/submissions/b27138ab-9c88-4996-a3de-1800ab096ebf

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution
    (a n2 l1 l2 l3 : Int)
    (ha : a ≥ 0 ∧ l1 ≥ a) (_hn : l1 ≥ n2 ∧ n2 ≥ 0)
    (hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = a + l1 + n2)
    (hab : a ≥ l1 + n2)
    (hweyl : l3 ≤ n2) :
    qmc3Gain2 a 0 0 l1 n2 0 l1 l2 l3 ≤ 2 * a := by
  have ha_eq : a = l1 := by omega
  have hn2_eq : n2 = 0 := by omega
  have hl3_eq : l3 = 0 := by omega
  have hl2_eq : l2 = l1 := by omega
  unfold qmc3Gain2 c2_3
  rw [ha_eq, hn2_eq, hl3_eq, hl2_eq]
  grind
