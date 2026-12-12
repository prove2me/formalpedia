-- Prove2me | solution 1 for NoncommutativeTraceGeometry.lazarevic_taylor_coeff_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:18:26.610563+00:00
-- url     : https://prove2.me/submissions/fa0bd0ae-608a-4169-8626-b3455a7e6f3b

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution :
    ∀ m : Nat, 3 ≤ m → 4 * (2 * m + 1) * (2 * m) * (2 * m - 1) + 3 < 3 ^ (2 * m + 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | m + 4, _ => by
    have ih := solution (m + 3) (by omega)
    have hpow : 3 ^ (2 * (m + 4) + 1) = 9 * 3 ^ (2 * (m + 3) + 1) := by
      have hexp : 2 * (m + 4) + 1 = (2 * (m + 3) + 1) + 2 := by omega
      rw [hexp, Nat.pow_add]
      grind
    have hpoly :
        4 * (2 * (m + 4) + 1) * (2 * (m + 4)) * (2 * (m + 4) - 1) + 3
        ≤ 9 * (4 * (2 * (m + 3) + 1) * (2 * (m + 3)) * (2 * (m + 3) - 1) + 3) := by
      have hm1 : 2 * (m + 4) - 1 = 2 * m + 7 := by omega
      have hm2 : 2 * (m + 3) - 1 = 2 * m + 5 := by omega
      rw [hm1, hm2]
      have hdiff :
          9 * (4 * (2 * (m + 3) + 1) * (2 * (m + 3)) * (2 * m + 5) + 3)
          = (4 * (2 * (m + 4) + 1) * (2 * (m + 4)) * (2 * m + 7) + 3)
            + (256 * m ^ 3 + 2208 * m ^ 2 + 6176 * m + 5568) := by
        grind
      omega
    omega
