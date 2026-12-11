-- Prove2me | solution 2 for QuantumGeneRegulation.T33_unified_nogo_three_quarters
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:10:38.605824+00:00
-- url     : https://prove2.me/submissions/2ddd9a97-3190-4ef4-80e3-0e6fa5815356

import Theorems.hex_47.hex_0a.Thm_QuantumGeneRegulation_T32_sos_detuning_nogo
import Theorems.hex_60.hex_b4.Thm_QuantumGeneRegulation_mul_sq_nonneg

open QuantumGeneRegulation

theorem solution (A d : Int) (hA : 1 ≤ A) :
    (2 ≤ A → A * A * (2 - A) ≤ d * d * (2 + A)) ∧
    (1 ≤ d * d → A * A * (2 - A) < d * d * (2 + A)) := by
  constructor
  · intro hA2
    have p1 : 0 ≤ (A - 2) * (A * A) := mul_sq_nonneg (A - 2) A (by omega)
    have p2 : 0 ≤ (2 + A) * (d * d) := mul_sq_nonneg (2 + A) d (by omega)
    have e1 : d * d * (2 + A) - A * A * (2 - A) = (A - 2) * (A * A) + (2 + A) * (d * d) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul]
      have c1 : d * d * 2 = 2 * (d * d) := Int.mul_comm (d * d) 2
      have c2 : d * d * A = A * (d * d) := Int.mul_comm (d * d) A
      have c3 : A * A * 2 = 2 * (A * A) := Int.mul_comm (A * A) 2
      have c4 : A * A * A = A * (A * A) := Int.mul_assoc A A A
      rw [c1, c2, c3, c4]
      omega
    omega
  · intro hd1
    have e1 : d * d * (2 + A) - A * A * (2 - A) =
              (A * (A * A) - 2 * (A * A) + A + 2) + (A + 2) * (d * d - 1) := by
      simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.mul_one]
      have c1 : d * d * 2 = 2 * (d * d) := Int.mul_comm (d * d) 2
      have c2 : d * d * A = A * (d * d) := Int.mul_comm (d * d) A
      have c3 : A * A * 2 = 2 * (A * A) := Int.mul_comm (A * A) 2
      have c4 : A * A * A = A * (A * A) := Int.mul_assoc A A A
      rw [c1, c2, c3, c4]
      omega
    have p1 : 0 < A * (A * A) - 2 * (A * A) + A + 2 := (T32_sos_detuning_nogo A (by omega)).2
    have p2 : 0 ≤ (A + 2) * (d * d - 1) := Int.mul_nonneg (by omega) (by omega)
    omega
