-- Prove2me | solution 1 for MagneticBrouwerK43.thm5_taylor_two_graph_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:20:29.583965+00:00
-- url     : https://prove2.me/submissions/ea824266-3462-4c8c-a5a2-a35bd9bffc50

theorem solution (q m : Int) :
    let n := q * q * q + 1
    let x := q * q - q + 1
    let N := m * n
    let k := N - x
    (N * (N - 1) - 2 * x * (N - m * (q * q + 1))) - k * (k + 1) =
      (2 * m - 1) * (q * (q - 1) * (q * q - q + 1)) := by
  intro n x N k
  have hstep1 : (N * (N - 1) - 2 * x * (N - m * (q * q + 1))) - k * (k + 1) =
      2 * m * (x * (q * q + 1) - n) - x * (x - 1) := by
    have hk : k = N - x := rfl
    have hN : N = m * n := rfl
    rw [hk]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_one, Int.mul_assoc]
    have c1 : N * x = x * N := Int.mul_comm N x
    have c2 : x * (m * (q * q)) = m * (x * (q * q)) := Int.mul_left_comm x m _
    have c3 : x * m = m * x := Int.mul_comm x m
    rw [hN] at c1 ⊢
    have c4 : m * (n * x) = x * (m * n) := by rw [← Int.mul_assoc, c1]
    omega
  have hfac1 : x * (q * q + 1) - n = q * (q - 1) * (q * q - q + 1) := by
    change (q * q - q + 1) * (q * q + 1) - (q * q * q + 1) = q * (q - 1) * (q * q - q + 1)
    simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_one, Int.one_mul, Int.mul_assoc]
    omega
  have hfac2 : x * (x - 1) = q * (q - 1) * (q * q - q + 1) := by
    change (q * q - q + 1) * (q * q - q + 1 - 1) = q * (q - 1) * (q * q - q + 1)
    have hs : q * q - q + 1 - 1 = q * (q - 1) := by rw [Int.mul_sub]; omega
    rw [hs, Int.mul_comm]
  rw [hstep1, hfac1, hfac2, Int.sub_mul]
  omega
