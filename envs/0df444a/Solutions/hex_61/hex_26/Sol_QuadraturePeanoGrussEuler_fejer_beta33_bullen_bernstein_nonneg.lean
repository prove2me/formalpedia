-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.fejer_beta33_bullen_bernstein_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:23:08.061578+00:00
-- url     : https://prove2.me/submissions/60196910-d2a2-40d2-bc12-7a21d14d35f4

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8
import Theorems.hex_09.hex_32.Thm_QuadraturePeanoGrussEuler_pow_nonneg_int
import Theorems.hex_95.hex_59.Thm_QuadraturePeanoGrussEuler_prod_nonneg_pow
import Theorems.hex_02.hex_e9.Thm_QuadraturePeanoGrussEuler_sq_nonneg_int

open QuadraturePeanoGrussEuler

theorem solution (x y p q : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    8 * y * (x + y) ^ 5 - 10 * y ^ 4 * (x + y) ^ 2 + 6 * y ^ 5 * (x + y) - y ^ 6
      = 8 * x ^ 5 * y + 40 * x ^ 4 * y ^ 2 + 80 * x ^ 3 * y ^ 3 + 70 * x ^ 2 * y ^ 4
        + 26 * x * y ^ 5 + 3 * y ^ 6 ∧
    0 ≤ 8 * x ^ 5 * y + 40 * x ^ 4 * y ^ 2 + 80 * x ^ 3 * y ^ 3 + 70 * x ^ 2 * y ^ 4
        + 26 * x * y ^ 5 + 3 * y ^ 6 ∧
    2 * (2 * p ^ 2 - 6 * p * q + 5 * q ^ 2) = (2 * p - 3 * q) ^ 2 + q ^ 2 ∧
    0 ≤ p ^ 4 * (2 * p ^ 2 - 6 * p * q + 5 * q ^ 2) := by
  have hsq1 : 0 ≤ (2 * p - 3 * q) ^ 2 := sq_nonneg_int _
  have hq2 : 0 ≤ q ^ 2 := sq_nonneg_int q
  have hquad : 0 ≤ 2 * p ^ 2 - 6 * p * q + 5 * q ^ 2 := by
    have hid : 2 * (2 * p ^ 2 - 6 * p * q + 5 * q ^ 2) = (2 * p - 3 * q) ^ 2 + q ^ 2 := by grind
    omega
  have hp4 : 0 ≤ p ^ 4 := by
    have : p ^ 4 = (p ^ 2) ^ 2 := by grind
    rw [this]; exact sq_nonneg_int _
  refine ⟨by grind, ?_, by grind, Int.mul_nonneg hp4 hquad⟩
  have t1 : 0 ≤ 8 * (x ^ 5 * y) := Int.mul_nonneg (by omega) (Int.mul_nonneg (pow_nonneg_int x hx 5) hy)
  have t2 : 0 ≤ 40 * (x ^ 4 * y ^ 2) := Int.mul_nonneg (by omega) (prod_nonneg_pow x y hx hy 4 2)
  have t3 : 0 ≤ 80 * (x ^ 3 * y ^ 3) := Int.mul_nonneg (by omega) (prod_nonneg_pow x y hx hy 3 3)
  have t4 : 0 ≤ 70 * (x ^ 2 * y ^ 4) := Int.mul_nonneg (by omega) (prod_nonneg_pow x y hx hy 2 4)
  have t5 : 0 ≤ 26 * (x * y ^ 5) := Int.mul_nonneg (by omega) (Int.mul_nonneg hx (pow_nonneg_int y hy 5))
  have t6 : 0 ≤ 3 * y ^ 6 := Int.mul_nonneg (by omega) (pow_nonneg_int y hy 6)
  grind
