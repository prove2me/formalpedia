-- Prove2me | solution 1 for GaussianEllipticWickTuran.am_gm_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:01:56.89667+00:00
-- url     : https://prove2.me/submissions/de494ab5-48ea-44f6-8ecf-877bfc2b2a84

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D
import Theorems.hex_aa.hex_19.Thm_GaussianEllipticWickTuran_int_sq_nonneg
import Theorems.hex_d6.hex_b8.Thm_GaussianEllipticWickTuran_int_sub_sq

open GaussianEllipticWickTuran

theorem solution (a b : Int) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have hid : (a + b) * (a + b) - 4 * (a * b) = (a - b) * (a - b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, int_sub_sq, Int.mul_comm b a]
    omega
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  omega
