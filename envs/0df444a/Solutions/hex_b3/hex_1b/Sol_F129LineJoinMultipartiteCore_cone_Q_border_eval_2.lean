-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.cone_Q_border_eval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:42:23.820729+00:00
-- url     : https://prove2.me/submissions/1b17a1d5-1935-409d-8524-fa8c30011c0f

theorem solution (n r : Int) :
    (n + r - 1) * r - (r - 1) * (n + r - 2) = n + 2 * r - 2 := by
  have h1 : (n + r - 1) * r = r * (n + r - 1) := Int.mul_comm (n + r - 1) r
  have h2 : r * (n + r - 1) = r * n + r * r - r := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_one]
  have h3 : (r - 1) * (n + r - 2) = r * (n + r - 2) - (n + r - 2) := by
    rw [Int.sub_mul, Int.one_mul]
  have h4 : r * (n + r - 2) = r * n + r * r - 2 * r := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_comm r 2]
  rw [h1, h2, h3, h4]
  omega
