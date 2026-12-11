-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm01_pos_nogo_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:14:01.715317+00:00
-- url     : https://prove2.me/submissions/ac252d79-ed6d-40ed-848d-69ac25c0ae6d

theorem solution (n a1 a2 b1 b2 : Int) :
    n * (n - 1) * ((a1 * a1 * (b1 * b1) - a2 * b2)
      - b1 * b1 * (a1 * a1 - a2)
      - a1 * a1 * (b1 * b1 - b2))
    = -(n * (n - 1) * ((a1 * a1 - a2) * (b1 * b1 - b2))) := by
  have h : (a1 * a1 * (b1 * b1) - a2 * b2)
      - b1 * b1 * (a1 * a1 - a2)
      - a1 * a1 * (b1 * b1 - b2)
      = -((a1 * a1 - a2) * (b1 * b1 - b2)) := by
    have h1 : b1 * b1 * (a1 * a1 - a2) = a1 * a1 * (b1 * b1) - a2 * (b1 * b1) := by
      rw [Int.mul_sub, Int.mul_comm (b1 * b1) (a1 * a1), Int.mul_comm (b1 * b1) a2]
    have h2 : a1 * a1 * (b1 * b1 - b2) = a1 * a1 * (b1 * b1) - a1 * a1 * b2 := by
      rw [Int.mul_sub]
    have h3 : (a1 * a1 - a2) * (b1 * b1 - b2)
        = a1 * a1 * (b1 * b1) - a1 * a1 * b2 - a2 * (b1 * b1) + a2 * b2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    rw [h1, h2, h3]
    omega
  rw [h, Int.mul_neg]
