-- Prove2me | solution 2 for DualChowExtensions.sq_binom_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:16:58.459947+00:00
-- url     : https://prove2.me/submissions/b7049e80-eb2d-4e09-ba3c-0235f8bafd48

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (A B x y : Int) :
    (A * x + B * y) * (A * x + B * y)
    = (A * A) * (x * x) + (2 * A * B) * (x * y) + (B * B) * (y * y) := by
  have swap4 : ∀ p q r w : Int, (p * q) * (r * w) = (p * r) * (q * w) := by
    intro p q r w; rw [Int.mul_assoc, Int.mul_left_comm q r w, ← Int.mul_assoc]
  simp only [Int.add_mul, Int.mul_add]
  have h1 : (A * x) * (A * x) = (A * A) * (x * x) := swap4 _ _ _ _
  have h2 : (A * x) * (B * y) = (A * B) * (x * y) := swap4 _ _ _ _
  have h3 : (B * y) * (A * x) = (A * B) * (x * y) := by
    rw [swap4, Int.mul_comm B A, Int.mul_comm y x]
  have h4 : (B * y) * (B * y) = (B * B) * (y * y) := swap4 _ _ _ _
  have h2AB : 2 * A * B * (x * y) = (A * B) * (x * y) + (A * B) * (x * y) := by
    rw [Int.mul_assoc 2 A B, Int.mul_assoc 2 (A * B) (x * y)]; omega
  rw [h1, h2, h3, h4, h2AB]; omega
