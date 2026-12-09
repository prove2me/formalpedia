-- Prove2me | solution 1 for QDeformedDiscreteRicci.dist2_general_c2_complete_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:08:11.447448+00:00
-- url     : https://prove2.me/submissions/bee97f55-8292-46a4-a69b-6a2ccbad5502

theorem solution (c2 w s : Int) :
    c2 * (c2 * (w * w) - 4 * (s * w))
      = (c2 * w - 2 * s) * (c2 * w - 2 * s) - 4 * (s * s) := by
  have hL : c2 * (c2 * (w * w) - 4 * (s * w))
      = (c2 * w) * (c2 * w) - 4 * (c2 * w * s) := by
    rw [Int.mul_sub]
    have a1 : c2 * (c2 * (w * w)) = (c2 * w) * (c2 * w) := by
      calc
        c2 * (c2 * (w * w)) = (c2 * c2) * (w * w) := (Int.mul_assoc _ _ _).symm
        _ = (c2 * c2) * w * w := (Int.mul_assoc (c2 * c2) w w).symm
        _ = c2 * (c2 * w) * w := by rw [Int.mul_assoc c2 c2 w]
        _ = c2 * (w * c2) * w := by rw [Int.mul_comm c2 w]
        _ = (c2 * w) * c2 * w := by rw [← Int.mul_assoc c2 w c2]
        _ = (c2 * w) * (c2 * w) := Int.mul_assoc (c2 * w) c2 w
    have a2 : c2 * (4 * (s * w)) = 4 * (c2 * w * s) := by
      calc
        c2 * (4 * (s * w)) = 4 * (c2 * (s * w)) := by rw [← Int.mul_assoc, Int.mul_comm c2 4, Int.mul_assoc]
        _ = 4 * (c2 * (w * s)) := by rw [Int.mul_comm s w]
        _ = 4 * (c2 * w * s) := by rw [← Int.mul_assoc c2 w s]
    rw [a1, a2]
  have hR : (c2 * w - 2 * s) * (c2 * w - 2 * s)
      = (c2 * w) * (c2 * w) - 4 * (c2 * w * s) + 4 * (s * s) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have b1 : c2 * w * (2 * s) = 2 * (c2 * w * s) := by
      rw [← Int.mul_assoc, Int.mul_comm (c2 * w) 2, Int.mul_assoc]
    have b2 : 2 * s * (c2 * w) = 2 * (c2 * w * s) := by
      rw [Int.mul_assoc, Int.mul_comm s (c2 * w)]
    have b3 : 2 * s * (2 * s) = 4 * (s * s) := by
      rw [Int.mul_assoc 2 s (2 * s), ← Int.mul_assoc s 2 s, Int.mul_comm s 2, Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2 (s * s)]
      omega
    rw [b1, b2, b3]
    omega
  rw [hL, hR]
  omega
