-- Prove2me | solution 2 for QuantumMolecularMotors.diff_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:12:43.553345+00:00
-- url     : https://prove2.me/submissions/97d41e16-90fc-48e2-bd58-f15f51b4f803

theorem solution (x y : Int) :
    (x - y) * (x + y) = x * x - y * y := by
  have h1 : (x - y) * (x + y) = x * (x + y) - y * (x + y) := Int.sub_mul x y (x + y)
  have h2 : x * (x + y) = x * x + x * y := Int.mul_add x x y
  have h3 : y * (x + y) = y * x + y * y := Int.mul_add y x y
  have h4 : y * x = x * y := Int.mul_comm y x
  omega
