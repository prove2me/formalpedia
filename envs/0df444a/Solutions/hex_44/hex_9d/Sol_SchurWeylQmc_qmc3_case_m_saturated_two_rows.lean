-- Prove2me | solution 1 for SchurWeylQmc.qmc3_case_m_saturated_two_rows
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:08:40.925612+00:00
-- url     : https://prove2.me/submissions/5a7a6f6e-477a-48d9-8808-7cdbf42d5291

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution
    (m3 n1 n2 n3 l1 l3 : Int)
    (hm3 : m3 ≥ 0 ∧ l1 ≥ m3)
    (hn : n1 ≥ n2 ∧ n2 ≥ n3 ∧ n3 ≥ 0)
    (hl : l1 ≥ l3 ∧ l3 ≥ 0)
    (hsum : 2 * l1 + l3 = 2 * l1 + m3 + (n1 + n2 + n3)) :
    qmc3Gain2 l1 l1 m3 n1 n2 n3 l1 l1 l3 ≤ 2 * (2 * l1 + m3) := by
  have hl3_eq : l3 = m3 + (n1 + n2 + n3) := by omega
  have hsq : n1 * n1 + n2 * n2 + n3 * n3 ≤ (n1 + n2 + n3) * (n1 + n2 + n3) := by
    have : (n1 + n2 + n3) * (n1 + n2 + n3) - (n1 * n1 + n2 * n2 + n3 * n3)
        = 2 * n1 * n2 + 2 * n1 * n3 + 2 * n2 * n3 := by grind
    have h1 : 0 ≤ 2 * n1 * n2 := Int.mul_nonneg (by omega) (by omega)
    have h2 : 0 ≤ 2 * n1 * n3 := Int.mul_nonneg (by omega) (by omega)
    have h3 : 0 ≤ 2 * n2 * n3 := Int.mul_nonneg (by omega) (by omega)
    omega
  have hmb : 0 ≤ 2 * m3 * (n1 + n2 + n3) := Int.mul_nonneg (by omega) (by omega)
  have hid : 2 * (2 * l1 + m3) - qmc3Gain2 l1 l1 m3 n1 n2 n3 l1 l1 l3
      = 4 * (l1 - l3) + 6 * m3 + 2 * n2 + 4 * n3
        + 2 * m3 * (n1 + n2 + n3)
        + ((n1 + n2 + n3) * (n1 + n2 + n3) - (n1 * n1 + n2 * n2 + n3 * n3)) := by
    unfold qmc3Gain2 c2_3
    rw [hl3_eq]; grind
  omega
