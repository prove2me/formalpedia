-- Prove2me | solution 2 for QuantumEnzymeCatalysis.T01_classical_3state_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:59:40.640195+00:00
-- url     : https://prove2.me/submissions/eede088e-0ba9-4d91-9fe8-9eeececf3cab

theorem solution (s kp : Int) :
    let u := s * kp
    2 * ((u + s + kp) * (u + s + kp)) - 6 * (u * (s + kp + 1)) =
    (u - s) * (u - s) + (u - kp) * (u - kp) + (s - kp) * (s - kp) := by
  intro u
  have h1 : (u + s + kp) * (u + s + kp) =
      u * u + s * s + kp * kp + 2 * (u * s) + 2 * (u * kp) + 2 * (s * kp) := by
    simp only [Int.add_mul, Int.mul_add]
    have c1 : s * u = u * s := Int.mul_comm s u
    have c2 : kp * u = u * kp := Int.mul_comm kp u
    have c3 : kp * s = s * kp := Int.mul_comm kp s
    rw [c1, c2, c3]; omega
  have h2 : u * (s + kp + 1) = u * s + u * kp + u := by
    simp only [Int.mul_add, Int.mul_one]
  have h3 : (u - s) * (u - s) = u * u - 2 * (u * s) + s * s := by
    simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm s u]; omega
  have h4 : (u - kp) * (u - kp) = u * u - 2 * (u * kp) + kp * kp := by
    simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm kp u]; omega
  have h5 : (s - kp) * (s - kp) = s * s - 2 * (s * kp) + kp * kp := by
    simp only [Int.sub_mul, Int.mul_sub]; rw [Int.mul_comm kp s]; omega
  have hu : s * kp = u := rfl
  rw [h1, h2, h3, h4, h5, hu]
  omega
