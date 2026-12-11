-- Prove2me | solution 1 for WeightedHermitianSquareEnergy.star_clique_rational_s_minus_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:53:14.105362+00:00
-- url     : https://prove2.me/submissions/679b2d89-195c-46d0-9488-a260389ec2eb

theorem solution (m : Int) :
    (m * m) * ((m * m + 1) * (m * m + 1)) + (m * m * m * m - 1) * (m * m) =
      2 * (m * m * m * m) * (m * m + 1) := by
  have hsq : (m * m + 1) * (m * m + 1) = m * m * m * m + 2 * (m * m) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have h4 : m * m * (m * m) = m * m * m * m := (Int.mul_assoc (m * m) m m).symm
    omega
  rw [hsq, Int.mul_add, Int.mul_add, Int.mul_one, Int.sub_mul, Int.one_mul]
  rw [Int.mul_add, Int.mul_one]
  have a1 : m * m * (m * m * m * m) = m * m * m * m * (m * m) := Int.mul_comm _ _
  have a2 : m * m * (2 * (m * m)) = 2 * (m * m * m * m) := by
    calc m * m * (2 * (m * m)) = 2 * (m * m * (m * m)) := by
          rw [← Int.mul_assoc, Int.mul_comm (m * m) 2, Int.mul_assoc]
      _ = 2 * (m * m * m * m) := by rw [← Int.mul_assoc (m * m) m m]
  have a3 : 2 * (m * m * m * m) * (m * m) = 2 * (m * m * m * m * (m * m)) :=
    Int.mul_assoc 2 _ _
  omega
