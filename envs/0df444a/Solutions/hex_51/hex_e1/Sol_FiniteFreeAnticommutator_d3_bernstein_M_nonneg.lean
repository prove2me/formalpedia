-- Prove2me | solution 1 for FiniteFreeAnticommutator.d3_bernstein_M_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:42:13.554029+00:00
-- url     : https://prove2.me/submissions/4f772c20-b84c-4c90-804f-df7135c9c309

import Theorems.hex_28.hex_a3.Thm_FiniteFreeAnticommutator_d3_bernstein_M_identity
import Theorems.hex_8f.hex_04.Thm_FiniteFreeAnticommutator_mul_nonneg_of_nonneg
import Theorems.hex_17.hex_31.Thm_FiniteFreeAnticommutator_sq_nonneg

open FiniteFreeAnticommutator

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let ta := 1 + x
    let u  := 1 - y
    0 ≤ ta * ta * ta * (u * u + 2) - 9 * ta * ta * u +
        ta * (6 * u * u + 3) - u * u * u - 2 * u := by
  dsimp only
  rw [d3_bernstein_M_identity]
  have h1y : 0 ≤ (1 - y) * (1 - y) := sq_nonneg (1 - y)
  have hx2 : 0 ≤ x * x := sq_nonneg x
  have hx3 : 0 ≤ x * x * x := mul_nonneg_of_nonneg hx2 hx
  have hy2 : 0 ≤ y * y := sq_nonneg y
  have t1 : 0 ≤ (2 + (1 - y) * (1 - y)) * (x * x * x) :=
    mul_nonneg_of_nonneg (by omega) hx3
  have t2 : 0 ≤ 3 * y * (1 + y) * (x * x) :=
    mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by omega) (by omega)) hx2
  have t3 : 0 ≤ 9 * (y * y) * x :=
    mul_nonneg_of_nonneg (by omega) hx
  have t4 : 0 ≤ (y * y) * (4 + y) :=
    mul_nonneg_of_nonneg hy2 (by omega)
  omega
