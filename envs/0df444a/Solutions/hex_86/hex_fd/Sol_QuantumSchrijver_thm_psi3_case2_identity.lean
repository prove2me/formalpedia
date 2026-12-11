-- Prove2me | solution 1 for QuantumSchrijver.thm_psi3_case2_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:44:44.856724+00:00
-- url     : https://prove2.me/submissions/f3e4e02d-0f52-490c-8dd6-e4bcc6c89130

theorem solution (s S : Int) :
    (S * S - 3 * (s * (S - s))) * (S * S) - (S * S - 2 * (s * (S - s))) * (S * S - 2 * (s * (S - s)))
      = s * (S - s) * ((S - 2 * s) * (S - 2 * s)) := by
  let u := s * (S - s)
  have h1 : (S - 2 * s) * (S - 2 * s) = S * S - 4 * u := by
    have h2s : S * (2 * s) = 2 * (S * s) := Int.mul_left_comm S 2 s
    have h2s2 : 2 * s * S = 2 * (S * s) := by rw [Int.mul_assoc, Int.mul_comm s S]
    have h4s : 2 * s * (2 * s) = 4 * (s * s) := by
      rw [Int.mul_assoc 2 s (2 * s), Int.mul_left_comm s 2 s, ← Int.mul_assoc 2 2 (s * s)]; omega
    have hsq : (S - 2 * s) * (S - 2 * s) = S * S - 4 * (S * s) + 4 * (s * s) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h2s, h2s2, h4s]; omega
    have hu : u = S * s - s * s := by
      show s * (S - s) = S * s - s * s
      rw [Int.mul_sub, Int.mul_comm s S]
    rw [hsq, hu]; omega
  have h2 : (S * S - 2 * u) * (S * S - 2 * u) = (S * S) * (S * S) - 4 * (u * (S * S)) + 4 * (u * u) := by
    have p1 : 2 * u * (S * S) = 2 * (u * (S * S)) := Int.mul_assoc 2 u (S * S)
    have p2 : S * S * (2 * u) = 2 * (u * (S * S)) := by rw [Int.mul_comm (S * S) (2 * u), Int.mul_assoc]
    have p3 : 2 * u * (2 * u) = 4 * (u * u) := by
      rw [Int.mul_assoc 2 u (2 * u), Int.mul_left_comm u 2 u, ← Int.mul_assoc 2 2 (u * u)]; omega
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, p1, p2, p3]; omega
  have h3 : (S * S - 3 * u) * (S * S) = (S * S) * (S * S) - 3 * (u * (S * S)) := by
    rw [Int.sub_mul, Int.mul_assoc 3 u (S * S)]
  have h4 : u * (S * S - 4 * u) = u * (S * S) - 4 * (u * u) := by
    rw [Int.mul_sub, Int.mul_left_comm u 4 u]
  show (S * S - 3 * u) * (S * S) - (S * S - 2 * u) * (S * S - 2 * u) = u * ((S - 2 * s) * (S - 2 * s))
  rw [h1, h2, h3, h4]
  omega
