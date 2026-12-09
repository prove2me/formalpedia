-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.clique_isolates_exact_energy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:51:54.481047+00:00
-- url     : https://prove2.me/submissions/187ba89b-fe43-4bd7-bf33-da881420a17a

theorem solution (a : Int) :
    27 * (2 * (2 * a - 1) * (2 * a + 2)) =
      3 * (8 * ((3 * a) * (3 * a)) + 12 * (3 * a) - 36) := by
  have h1 : (2 * a - 1) * (2 * a + 2) = 4 * (a * a) + 2 * a - 2 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_add]
    have c1 : 2 * a * (2 * a) = 4 * (a * a) := by
      rw [Int.mul_assoc 2 a _, ← Int.mul_assoc a 2 a, Int.mul_comm a 2, Int.mul_assoc 2 a a]; omega
    have c2 : 2 * a * 2 = 4 * a := by rw [Int.mul_comm (2 * a) 2]; omega
    omega
  have h2 : (3 * a) * (3 * a) = 9 * (a * a) := by
    rw [Int.mul_assoc 3 a _, ← Int.mul_assoc a 3 a, Int.mul_comm a 3, Int.mul_assoc 3 a a]; omega
  have h3 : 2 * (2 * a - 1) * (2 * a + 2) = 2 * ((2 * a - 1) * (2 * a + 2)) :=
    Int.mul_assoc 2 (2 * a - 1) (2 * a + 2)
  omega
