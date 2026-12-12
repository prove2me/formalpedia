-- Prove2me | solution 1 for QuantumKineticProofreading.T32_chiral_triangle_rectification_exact_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T09:04:42.770022+00:00
-- url     : https://prove2.me/submissions/5e2fa281-e419-4f0c-8cde-a84c289be0fe

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading
theorem solution (y q : Int) (hq : 0 < q) :
    0 < 4 * (y * y - 3 * y * q + 3 * (q * q)) ∧
    (7 * (y * y - 3 * y * q + 3 * (q * q)) - (y * y + 3 * y * q + 3 * (q * q))) *
    (7 * (y * y - 3 * y * q + 3 * (q * q)) - (y * y + 3 * y * q + 3 * (q * q))) ≤
    48 * ((y * y - 3 * y * q + 3 * (q * q)) * (y * y - 3 * y * q + 3 * (q * q))) := by
  have sq : ∀ w : Int, 0 ≤ w * w := fun w => by
    rcases Int.le_total 0 w with h | h
    · exact Int.mul_nonneg h h
    · have h2 := Int.mul_nonneg (show 0 ≤ -w by omega) (show 0 ≤ -w by omega)
      have e : (-w) * (-w) = w * w := Int.neg_mul_neg w w
      omega
  have h1 := sq (2 * y - 3 * q)
  have h2 : 0 < q * q := Int.mul_pos hq hq
  have h3 := sq (y * y - 3 * (q * q))
  exact ⟨by grind, by grind⟩
