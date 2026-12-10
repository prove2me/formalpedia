-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm01_frobenius_indicial_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:32:37.538764+00:00
-- url     : https://prove2.me/submissions/f33f3aaa-add3-4e2e-8401-c06b84683ee9

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem solution (n d : Int) :
    (n - d) * (n - d - 1) - d * (d + 1) = n * (n - 2 * d - 1) := by
  have h1 : (n - d) * (n - d - 1) - d * (d + 1) =
      n * n - 2 * (n * d) - n := by
    calc (n - d) * (n - d - 1) - d * (d + 1)
        = (n * n - n * d - n - d * n + d * d + d) - (d * d + d) := by
            simp [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.mul_one]
            omega
      _ = n * n - 2 * (n * d) - n := by
            rw [Int.mul_comm d n]
            omega
  have h2 : n * (n - 2 * d - 1) = n * n - 2 * (n * d) - n := by
    calc n * (n - 2 * d - 1)
        = n * n - n * (2 * d) - n * 1 := by
            simp [Int.mul_sub]
      _ = n * n - 2 * (n * d) - n := by
            rw [Int.mul_left_comm, Int.mul_one]
  rw [h1, h2]
