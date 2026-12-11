-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T12_erlang4_dephasing_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:02:28.81379+00:00
-- url     : https://prove2.me/submissions/dafec395-52e2-4597-8b63-9def9fa3f3bd

import Theorems.hex_03.hex_9e.Thm_QuantumEnzymeCatalysis_mul_sq_nonneg

open QuantumEnzymeCatalysis

theorem solution (A d : Int) (h5 : 6 ≤ 5 * A) :
    A * A * (6 - 5 * A) ≤ d * d * (6 + 5 * A) := by
  have p1 : 0 ≤ (5 * A - 6) * (A * A) := mul_sq_nonneg (5 * A - 6) A (by omega)
  have p2 : 0 ≤ (6 + 5 * A) * (d * d) := mul_sq_nonneg (6 + 5 * A) d (by omega)
  have e1 : d * d * (6 + 5 * A) - A * A * (6 - 5 * A) =
            (5 * A - 6) * (A * A) + (6 + 5 * A) * (d * d) := by
    simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul]
    have c1 : d * d * 6 = 6 * (d * d) := Int.mul_comm _ _
    have c2 : d * d * (5 * A) = 5 * A * (d * d) := Int.mul_comm _ _
    have c3 : A * A * 6 = 6 * (A * A) := Int.mul_comm _ _
    have c4 : A * A * (5 * A) = 5 * A * (A * A) := Int.mul_comm _ _
    rw [c1, c2, c3, c4]; omega
  omega
