-- Prove2me | solution 1 for QuantumEpigenetics.T19_transverse_3d_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:03:46.237082+00:00
-- url     : https://prove2.me/submissions/60a375e1-5cf7-4efc-88f6-b835a7d577af

theorem solution (s g x y z : Int) :
    (y * y + z * z) * (2 * (s - g) * (x * x))
      - (x * x) * (2 * (s * (y * y) + s * (z * z) - g * (y * y)))
      = -(2 * g * (x * x) * (z * z)) := by
  have h1 : (y * y + z * z) * (2 * (s - g) * (x * x))
      = (x * x) * (2 * (s - g) * (y * y + z * z)) := by
    rw [Int.mul_comm (y * y + z * z), Int.mul_assoc (2 * (s - g)), Int.mul_comm (x * x),
        ← Int.mul_assoc (2 * (s - g)), Int.mul_comm (2 * (s - g) * (y * y + z * z))]
  rw [h1, ← Int.mul_sub]
  have h2 : 2 * (s - g) * (y * y + z * z) - 2 * (s * (y * y) + s * (z * z) - g * (y * y))
      = -(2 * g * (z * z)) := by
    rw [Int.mul_sub, Int.mul_add, Int.sub_mul, Int.sub_mul,
        Int.mul_assoc 2 s (y * y), Int.mul_assoc 2 s (z * z),
        Int.mul_assoc 2 g (y * y), Int.mul_assoc 2 g (z * z)]
    omega
  rw [h2, Int.mul_neg]
  have h3 : x * x * (2 * g * (z * z)) = 2 * g * (x * x) * (z * z) := by
    rw [← Int.mul_assoc (x * x) (2 * g) (z * z), Int.mul_comm (x * x) (2 * g)]
  rw [h3]
