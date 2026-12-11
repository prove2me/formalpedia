-- Prove2me | solution 1 for CondExpCurvatureJump.popa_protection_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:30:06.66215+00:00
-- url     : https://prove2.me/submissions/ac3e88a3-b2ef-495e-8924-59aa5ef66abd

import Mathlib.Tactic
import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (p q k1 k2 g1 g2 c12 : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2) (hc12 : 0 ≤ c12) :
    min (p * k1) (q * k2) * (p * g1 + q * g2) ≤
      p * p * k1 * g1 + q * q * k2 * g2 + p * q * c12 := by
  have h1 : min (p * k1) (q * k2) * (p * g1) ≤ p * k1 * (p * g1) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_nonneg hp hg1)
  have h2 : min (p * k1) (q * k2) * (q * g2) ≤ q * k2 * (q * g2) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hq hg2)
  have h3 := mul_nonneg (mul_nonneg hp hq) hc12
  nlinarith
