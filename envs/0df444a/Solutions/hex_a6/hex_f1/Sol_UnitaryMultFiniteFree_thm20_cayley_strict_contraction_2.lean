-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm20_cayley_strict_contraction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:18:50.944332+00:00
-- url     : https://prove2.me/submissions/b2872075-5070-447b-953e-c2acf25b5d88

theorem solution (A B : Int) (hB : 0 < B) :
    (2 - B) * (2 - B) + A * A < (2 + B) * (2 + B) + A * A := by
  have h1 : (2 - B) * (2 - B) = 4 - 4 * B + B * B := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm B 2]
    omega
  have h2 : (2 + B) * (2 + B) = 4 + 4 * B + B * B := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm B 2]
    omega
  rw [h1, h2]
  omega
