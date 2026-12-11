-- Prove2me | solution 2 for QuantumGeneRegulation.T03_classical_koff_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:03:13.720139+00:00
-- url     : https://prove2.me/submissions/14d43918-f733-4ab8-87fb-7c9095096513

theorem solution (a b g : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 0 ≤ g) :
    (a + 1) * (a + 1 + g) ≤ (a + b + 1) * (a + b + 1 + g) := by
  have h1 : (a + b + 1) * (a + b + 1 + g) - (a + 1) * (a + 1 + g) =
            b * (2 * a + b + 2 + g) := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have c1 : b * a = a * b := Int.mul_comm b a
    have c2 : b * g = g * b := Int.mul_comm b g
    have c3 : b * (2 * a) = 2 * (a * b) := by
      rw [← Int.mul_assoc, Int.mul_comm b 2, Int.mul_assoc, c1]
    rw [c1, c2, c3]
    omega
  have hnn : 0 ≤ b * (2 * a + b + 2 + g) := Int.mul_nonneg hb (by omega)
  omega
