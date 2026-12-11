-- Prove2me | solution 2 for WeightedHermitianSquareEnergy.edge_coupling_cs_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:52:23.23585+00:00
-- url     : https://prove2.me/submissions/77b5ed7b-d109-45a0-a9e3-468588f5762e

theorem solution (a b x y : Int) :
    a * b * ((x + y) * (x + y)) <=
      a * (a + b) * (x * x) + b * (a + b) * (y * y) := by
  have hsq : 0 <= (a * x - b * y) * (a * x - b * y) := by
    by_cases h : 0 <= a * x - b * y
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hexp : (a * x - b * y) * (a * x - b * y) =
      a * a * (x * x) - 2 * (a * b * (x * y)) + b * b * (y * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : a * x * (a * x) = a * a * (x * x) := by
      calc a * x * (a * x) = a * (x * (a * x)) := Int.mul_assoc a x (a * x)
        _ = a * ((a * x) * x) := by rw [Int.mul_comm x (a * x)]
        _ = a * (a * (x * x)) := by rw [Int.mul_assoc a x x]
        _ = a * a * (x * x) := (Int.mul_assoc a a (x * x)).symm
    have c2 : b * y * (b * y) = b * b * (y * y) := by
      calc b * y * (b * y) = b * (y * (b * y)) := Int.mul_assoc b y (b * y)
        _ = b * ((b * y) * y) := by rw [Int.mul_comm y (b * y)]
        _ = b * (b * (y * y)) := by rw [Int.mul_assoc b y y]
        _ = b * b * (y * y) := (Int.mul_assoc b b (y * y)).symm
    have c3 : a * x * (b * y) = a * b * (x * y) := by
      calc a * x * (b * y) = a * (x * (b * y)) := Int.mul_assoc a x (b * y)
        _ = a * ((b * y) * x) := by rw [Int.mul_comm x (b * y)]
        _ = a * (b * (y * x)) := by rw [Int.mul_assoc b y x]
        _ = a * (b * (x * y)) := by rw [Int.mul_comm y x]
        _ = a * b * (x * y) := (Int.mul_assoc a b (x * y)).symm
    have c4 : b * y * (a * x) = a * b * (x * y) := by
      rw [Int.mul_comm (b * y) (a * x), c3]
    omega
  have hlhs : a * b * ((x + y) * (x + y)) =
      a * b * (x * x) + 2 * (a * b * (x * y)) + a * b * (y * y) := by
    have hxy : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hc : y * x = x * y := Int.mul_comm y x
      omega
    rw [hxy, Int.mul_add, Int.mul_add]
    have h2 : a * b * (2 * (x * y)) = 2 * (a * b * (x * y)) := by
      rw [← Int.mul_assoc, Int.mul_comm (a * b) 2, Int.mul_assoc]
    omega
  have hrhs1 : a * (a + b) * (x * x) = a * a * (x * x) + a * b * (x * x) := by
    rw [Int.mul_add, Int.add_mul]
  have hrhs2 : b * (a + b) * (y * y) = a * b * (y * y) + b * b * (y * y) := by
    rw [Int.mul_add, Int.add_mul]
    have hc : b * a = a * b := Int.mul_comm b a
    rw [hc]
  omega
