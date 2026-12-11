-- Prove2me | solution 1 for QuantumEpigenetics.cube_amgm_d3_aux
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:03:07.025429+00:00
-- url     : https://prove2.me/submissions/064e6a36-f990-4ed9-940d-fea757ff79bb

theorem solution (q t : Int) :
    (3 * q + t) * (3 * q + t) * (3 * q + t) - 27 * ((q + t) * (q * q)) = t * t * (9 * q + t) := by
  have hsq : (3 * q + t) * (3 * q + t) = 9 * (q * q) + 6 * (q * t) + t * t := by
    simp only [Int.add_mul, Int.mul_add]
    have a1 : 3 * q * (3 * q) = 9 * (q * q) := by
      rw [Int.mul_assoc, ← Int.mul_assoc q 3 q, Int.mul_comm q 3, Int.mul_assoc 3 q q, ← Int.mul_assoc]
      rfl
    have a2 : 3 * q * t = 3 * (q * t) := Int.mul_assoc 3 q t
    have a3 : t * (3 * q) = 3 * (q * t) := by
      rw [Int.mul_comm t (3 * q), Int.mul_assoc 3 q t]
    rw [a1, a2, a3]; omega
  rw [hsq]
  simp only [Int.add_mul, Int.mul_add]
  have b1 : 9 * (q * q) * (3 * q) = 27 * (q * (q * q)) := by
    rw [Int.mul_comm (9 * (q * q)) (3 * q), Int.mul_assoc 3 q (9 * (q * q)),
        Int.mul_comm q (9 * (q * q)), Int.mul_assoc 9 (q * q) q, ← Int.mul_assoc 3 9,
        Int.mul_comm (q * q) q]; rfl
  have b2 : 9 * (q * q) * t = 9 * (t * (q * q)) := by
    rw [Int.mul_assoc 9 (q * q) t, Int.mul_comm (q * q) t]
  have b3 : 6 * (q * t) * (3 * q) = 18 * (t * (q * q)) := by
    rw [Int.mul_comm (6 * (q * t)) (3 * q), Int.mul_assoc 3 q (6 * (q * t)),
        Int.mul_comm q (6 * (q * t)), Int.mul_assoc 6 (q * t) q, ← Int.mul_assoc 3 6,
        Int.mul_comm q t, Int.mul_assoc t q q]; rfl
  have b4 : 6 * (q * t) * t = 6 * (q * (t * t)) := by
    rw [Int.mul_assoc 6 (q * t) t, Int.mul_assoc q t t]
  have b5 : t * t * (3 * q) = 3 * (q * (t * t)) := by
    rw [Int.mul_comm (t * t) (3 * q), Int.mul_assoc 3 q (t * t)]
  have b6 : t * t * (9 * q) = 9 * (q * (t * t)) := by
    rw [Int.mul_comm (t * t) (9 * q), Int.mul_assoc 9 q (t * t)]
  rw [b1, b2, b3, b4, b5, b6]
  omega
