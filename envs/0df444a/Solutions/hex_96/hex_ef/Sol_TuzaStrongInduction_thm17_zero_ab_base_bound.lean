-- Prove2me | solution 1 for TuzaStrongInduction.thm17_zero_ab_base_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T16:35:37.60004+00:00
-- url     : https://prove2.me/submissions/c47ea6ce-e1ec-49eb-ae31-78c263d1b8f7

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction in
theorem solution (n tau p q : Int)
    (hn : 0 ≤ n) (hq : 0 < q) (hpq : 2 * q ≤ p) (hI2_zero : 2 * tau ≤ 3 * n) :
    q * tau ≤ p * n := by
  have h1 : 3 * q * n ≤ 2 * p * n := by
    have : 3 * q ≤ 2 * p := by omega
    exact Int.mul_le_mul_of_nonneg_right this hn
  have h2 : 2 * q * tau ≤ 3 * q * n := by
    have hq0 : 0 ≤ q := by omega
    have := Int.mul_le_mul_of_nonneg_left hI2_zero hq0
    -- q * (2 * tau) <= q * (3 * n)
    have eqL : q * (2 * tau) = 2 * q * tau := by
      rw [← Int.mul_assoc, Int.mul_comm q 2]
    have eqR : q * (3 * n) = 3 * q * n := by
      rw [← Int.mul_assoc, Int.mul_comm q 3]
    omega
  have h3 : 2 * (q * tau) ≤ 2 * (p * n) := by
    have eL : 2 * (q * tau) = 2 * q * tau := by rw [Int.mul_assoc]
    have eR : 2 * (p * n) = 2 * p * n := by rw [Int.mul_assoc]
    omega
  omega
