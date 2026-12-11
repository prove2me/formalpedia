-- Prove2me | solution 2 for CondExpCurvatureJump.popa_protection_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:30:56.914341+00:00
-- url     : https://prove2.me/submissions/e0f0af0f-b379-4fc6-bcdc-7345369c9e4c

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (p q k1 k2 g1 g2 c12 : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hc12 : 0 ≤ c12) :
    min (p * k1) (q * k2) * (p * g1 + q * g2) ≤
      p * p * k1 * g1 + q * q * k2 * g2 + p * q * c12 := by
  have h1 : min (p * k1) (q * k2) * (p * g1) ≤ (p * k1) * (p * g1) :=
    Int.mul_le_mul_of_nonneg_right (Int.min_le_left _ _) (Int.mul_nonneg hp hg1)
  have h2 : min (p * k1) (q * k2) * (q * g2) ≤ (q * k2) * (q * g2) :=
    Int.mul_le_mul_of_nonneg_right (Int.min_le_right _ _) (Int.mul_nonneg hq hg2)
  have h3 : 0 ≤ p * q * c12 := Int.mul_nonneg (Int.mul_nonneg hp hq) hc12
  have heq : min (p * k1) (q * k2) * (p * g1 + q * g2) =
             min (p * k1) (q * k2) * (p * g1) + min (p * k1) (q * k2) * (q * g2) := by grind
  have hr1 : (p * k1) * (p * g1) = p * p * k1 * g1 := by grind
  have hr2 : (q * k2) * (q * g2) = q * q * k2 * g2 := by grind
  omega
