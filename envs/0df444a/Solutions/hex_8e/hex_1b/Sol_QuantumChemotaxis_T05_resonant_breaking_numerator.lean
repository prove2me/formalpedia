-- Prove2me | solution 1 for QuantumChemotaxis.T05_resonant_breaking_numerator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:59:27.107717+00:00
-- url     : https://prove2.me/submissions/cc318524-f09f-41cb-82ae-4b2f6387f5b0

theorem solution (A y rn rd : Int) :
    (rd * rd * ((A + y) * (A + y)) - rn * rn * (A * A - 2 * y)) * A -
    (rd * rd - rn * rn) * ((A + y) * ((A + y) * (A + y))) =
    y * (rn * rn * (3 * (A * A) + 3 * (A * y) + 2 * A + y * y) -
         rd * rd * ((A + y) * (A + y))) := by
  let S2 : Int := (A + y) * (A + y)
  let R : Int := rn * rn
  let D : Int := rd * rd
  have hS3 : (A + y) * ((A + y) * (A + y)) = S2 * (A + y) := by
    simp only [S2]; rw [Int.mul_comm (A + y) ((A + y) * (A + y))]
  have h1 : (D * S2 - R * (A * A - 2 * y)) * A - (D - R) * (S2 * (A + y)) =
            R * (S2 * (A + y) - (A * A - 2 * y) * A) - D * S2 * y := by
    have s1 : (D * S2 - R * (A * A - 2 * y)) * A = D * S2 * A - R * ((A * A - 2 * y) * A) := by
      rw [Int.sub_mul, Int.mul_assoc R]
    have s2 : (D - R) * (S2 * (A + y)) = D * S2 * A + D * S2 * y - R * (S2 * (A + y)) := by
      rw [Int.sub_mul, ← Int.mul_assoc D S2 (A + y), Int.mul_add (D * S2) A y]
    have s3 : R * (S2 * (A + y) - (A * A - 2 * y) * A) =
              R * (S2 * (A + y)) - R * ((A * A - 2 * y) * A) := Int.mul_sub _ _ _
    rw [s1, s2, s3]
    omega
  have h2 : S2 * (A + y) - (A * A - 2 * y) * A =
            y * (3 * (A * A) + 3 * (A * y) + 2 * A + y * y) := by
    have cub : S2 * (A + y) =
               A * (A * A) + 3 * (A * (A * y)) + 3 * (A * (y * y)) + y * (y * y) := by
      simp only [S2, Int.add_mul, Int.mul_add]
      have a1 : y * A = A * y := Int.mul_comm y A
      have a2 : A * A * A = A * (A * A) := Int.mul_assoc A A A
      have a3 : A * y * A = A * (A * y) := by rw [Int.mul_assoc, Int.mul_comm y A]
      have a4 : y * A * A = A * (A * y) := by rw [a1, a3]
      have a5 : A * A * y = A * (A * y) := Int.mul_assoc A A y
      have a6 : A * y * y = A * (y * y) := Int.mul_assoc A y y
      have a7 : y * A * y = A * (y * y) := by rw [a1, a6]
      have a8 : y * y * A = A * (y * y) := Int.mul_comm (y * y) A
      have a9 : y * y * y = y * (y * y) := Int.mul_assoc y y y
      rw [a2, a3, a4, a5, a6, a7, a8, a9]
      omega
    have sub2 : (A * A - 2 * y) * A = A * (A * A) - 2 * (A * y) := by
      rw [Int.sub_mul, Int.mul_assoc A A A, Int.mul_assoc 2 y A, Int.mul_comm y A]
    have rhs2 : y * (3 * (A * A) + 3 * (A * y) + 2 * A + y * y) =
                3 * (A * (A * y)) + 3 * (A * (y * y)) + 2 * (A * y) + y * (y * y) := by
      simp only [Int.mul_add]
      have b1 : y * (3 * (A * A)) = 3 * (A * (A * y)) := by
        rw [Int.mul_comm y (3 * (A * A)), Int.mul_assoc, Int.mul_assoc]
      have b2 : y * (3 * (A * y)) = 3 * (A * (y * y)) := by
        rw [Int.mul_comm y (3 * (A * y)), Int.mul_assoc, Int.mul_assoc]
      have b3 : y * (2 * A) = 2 * (A * y) := by
        rw [Int.mul_comm y (2 * A), Int.mul_assoc]
      rw [b1, b2, b3]
    rw [cub, sub2, rhs2]
    omega
  change (D * S2 - R * (A * A - 2 * y)) * A - (D - R) * ((A + y) * ((A + y) * (A + y))) =
         y * (R * (3 * (A * A) + 3 * (A * y) + 2 * A + y * y) - D * S2)
  rw [hS3, h1, h2]
  have f1 : R * (y * (3 * (A * A) + 3 * (A * y) + 2 * A + y * y)) =
            y * (R * (3 * (A * A) + 3 * (A * y) + 2 * A + y * y)) := by
    rw [← Int.mul_assoc, Int.mul_comm R y, Int.mul_assoc]
  have f2 : D * S2 * y = y * (D * S2) := Int.mul_comm (D * S2) y
  rw [f1, f2, ← Int.mul_sub]
