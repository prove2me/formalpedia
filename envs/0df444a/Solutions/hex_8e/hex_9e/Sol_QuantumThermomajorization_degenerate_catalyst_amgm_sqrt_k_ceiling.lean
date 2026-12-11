-- Prove2me | solution 1 for QuantumThermomajorization.degenerate_catalyst_amgm_sqrt_k_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:26:37.234914+00:00
-- url     : https://prove2.me/submissions/884cc376-acdb-4585-8ca9-10fd2c376b27

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int
import Theorems.hex_4d.hex_cd.Thm_QuantumThermomajorization_sq_nonneg_int

open QuantumThermomajorization

theorem solution (k m a b : Int)
    (hm : 1 ≤ m) (hmk : m < k) (ha : 0 < a) :
    -- Universal AM-GM defect for k*m*c_1 + 1/c_1 >= 2*sqrt(k*m):
    (k * m * (a * a) + b * b) * (k * m * (a * a) + b * b) - 4 * k * m * (a * a) * (b * b)
      = (k * m * (a * a) - b * b) * (k * m * (a * a) - b * b) ∧
    4 * k * m * (a * a) * (b * b) ≤ (k * m * (a * a) + b * b) * (k * m * (a * a) + b * b) ∧
    -- Strict positivity of (k - m) and denominator k*m*a^2 - 2*m*a*b + b^2:
    0 < k - m ∧
    0 < k * m * (a * a) - 2 * m * a * b + b * b := by
  have hsq : 0 ≤ (k * m * (a * a) - b * b) * (k * m * (a * a) - b * b) :=
    sq_nonneg_int (k * m * (a * a) - b * b)
  have hident : (k * m * (a * a) + b * b) * (k * m * (a * a) + b * b) - 4 * k * m * (a * a) * (b * b)
      = (k * m * (a * a) - b * b) * (k * m * (a * a) - b * b) := by grind
  have hden_pos : 0 < k * m * (a * a) - 2 * m * a * b + b * b := by
    -- k*m*a^2 - 2*m*a*b + b^2 = (m*a - b)^2 + m*(k - m)*a^2 > 0!
    have hs1 : 0 ≤ (m * a - b) * (m * a - b) := sq_nonneg_int (m * a - b)
    have ha2 : 0 < a * a := mul_pos_int ha ha
    have hkm : 0 < m * (k - m) := mul_pos_int (by omega) (by omega)
    have hs2 : 0 < (m * (k - m)) * (a * a) := mul_pos_int hkm ha2
    have hdecomp : k * m * (a * a) - 2 * m * a * b + b * b
        = (m * a - b) * (m * a - b) + (m * (k - m)) * (a * a) := by grind
    omega
  exact ⟨hident, by omega, by omega, hden_pos⟩
