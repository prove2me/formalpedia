-- Prove2me | solution 1 for QuantumEpigenetics.T18_adler_angular_decoupling_3d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:03:35.007066+00:00
-- url     : https://prove2.me/submissions/2ea33bb8-c89f-4129-91e9-8ea5515aed83

theorem solution (s g w y z : Int) :
    z * ((s - g) * y - w * z) - y * (s * z + w * y) = -(w * (y * y + z * z)) - g * (y * z) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_add]
  have h1 : z * (s * y) = y * (s * z) := by
    rw [← Int.mul_assoc, Int.mul_comm z s, Int.mul_assoc, Int.mul_comm z y,
        ← Int.mul_assoc, Int.mul_comm s y, Int.mul_assoc]
  have h2 : z * (g * y) = g * (y * z) := by
    rw [Int.mul_comm z (g * y), Int.mul_assoc]
  have h3 : z * (w * z) = w * (z * z) := by
    rw [← Int.mul_assoc, Int.mul_comm z w, Int.mul_assoc]
  have h4 : y * (w * y) = w * (y * y) := by
    rw [← Int.mul_assoc, Int.mul_comm y w, Int.mul_assoc]
  rw [h1, h2, h3, h4]
  omega
